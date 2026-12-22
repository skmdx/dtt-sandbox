# 構文と型判断の仕様

本書は `AlgebraicScope.v`、`AlgebraicSyntax.v`、`AlgebraicKernel.v` の現行定義を説明する。厳密な定義と推論規則の正本はこれらの Rocq ファイルである。通常の λΠ 計算からの変換は [surface elaboration](surface_elaboration.md)、証明済みの性質と決定手続きは [メタ理論](metatheory.md) を参照。

## 1. 構文

束縛する変数の種類はステージ変数と項変数（`Axis = Stage | Term`）。参照の構文は共通:

```text
D          ::= 整数座標（D）
Ref        ::= FVar D | BVar nat
StageBase  ::= Ordinal nat | StageVar Ref
StageExpr  ::= (base : StageBase, offset : nat)
StageUse   ::= Atom | Universe
Coord      ::= StageCoord StageUse StageExpr | TermCoord Ref
Role       ::= Lambda | Pi
Binder     ::= Stg bool | Trm
Shape      ::= Seal SealMode | Positive Binder Role | Negative Axis
Cell       ::= (shape : Shape, args : list tm)
tm         ::= Node (cells : list Cell) (head : Coord)
```

自由変数の参照は宣言を識別する整数キー、局所参照は 0 始まりの de Bruijn index。ステージ式は序数基底またはステージ参照に自然数 offset を加えた形であり、項変数とは直和で区別される。

セルの形状は三種類。束縛セル（`Positive`）は束縛子とλ/Πの区別、適用セル（`Negative`）は引数の種類を持つ。文脈制限セル（`Seal`、以下シール）は文脈射影を指定する。セルの引数は現在の文脈で処理し、後続の構文にはスコープ更新を適用する。

| セル | 副枝 | 継続 |
| --- | --- | --- |
| `Positive Trm Lambda/Pi` | 項型 1 個 | 局所項を 1 束縛 |
| `Positive (Stg l) Lambda/Pi` | 上界 1 個と下界の列（ステージ原子） | 局所ステージを 1 束縛 |
| `Negative Term` | 項引数 1 個 | スコープ不変 |
| `Negative Stage` | ステージ引数 1 個 | スコープ不変 |
| `Seal m` | なし | 参照可能な変数の種類を制限 |

`Stg l` の `l` は極限序数に制限するかを表す。ステージ原子は `stage s`、宇宙は `univ s`、項変数は `var v` と書く。

`c |>> M`（`prepend c M`）は継続 `M` の前にセル `c` を追加する。通常の適用 `F P` のとき、適用セルは引数 `P` を副枝に取り、関数 `F` の**前**に置く。

```coq
From VTape Require Import AlgebraicKernel.
Import Algebraic.

Definition U n := univ (mkStage (Ordinal 0) n).
(* lambda (x : U_1). x *)
Definition identity1 := prepend (cell_term Lambda (U 1)) (var (BVar 0)).
(* (lambda (x : U_1). x) U_0 *)
Definition example_application := prepend (cell_apply Term (U 0)) identity1.
Compute (develop example_application).
```

`structuralb` はセルの引数個数を再帰的に検査する。これだけでは型付けやスコープの妥当性は保証されない。スコープ検査は `scoped a x M`、生構文のスコープ妥当性は `raw_wf M`、文脈内の妥当性は型判断で扱う。

### テープの共通走査

`AlgebraicSyntax.v` の `tape_para` は、ヘッドの場合とセルの場合だけを指定してテープ全体を再帰的に処理する共通走査である。セルの場合には元のセル、各副枝の再帰結果、元の継続とその再帰結果を受け取る。

```text
tape_para leaf cell (c |>> M)
  = cell c (map (tape_para leaf cell) (args c)) M
           (tape_para leaf cell M)
```

結果型を状態から結果への関数とすれば、副枝と継続に異なる状態を与えられる。元の継続も受け取るので、シールで操作対象の軸を遮断された場合には継続をそのまま選べる。

構造検査 `structuralb`、スコープ検査 `scoped`、引き上げ `lift`、部分編集 `edit`、完全並列展開の走査 `parallel_raw`、真正縮約の列挙 `contract_successors` をこの共通走査として実装する。判断核の推論規則は変更せず、各セルでの再帰式を保つ。この共通走査そのものに一般の代入合成則や圏論的普遍性を仮定していない。

## 2. スコープと文脈制限

項変数・ステージ変数を自由・局所で区別した四種類の参照可能性には、次の半順序を定める。

```text
             Local Term
             /        \
    Local Stage     Free Term
             \        /
              Free Stage
```

参照可能な変数の範囲を表す深さは `ScopeAxis -> nat`。各軸の作用は

```text
x'(a) = bit(keep(a)) * x(a) + increment(a)
```

で定まる。この更新関数には恒等関数と合成 `compose_action` があり、合成の結合律および実行との可換性が証明されている。

束縛セルは対応する局所変数の深さだけを 1 増やし、適用セルは文脈を変更しない。シールが保持する変数の種類は上の半順序の下方閉集合である。すべてを保持する場合は恒等更新なので、シールには全体集合以外の下方閉集合だけを指定する。

| `SealMode` | 参照可能な変数の種類 |
| --- | --- |
| `None` | なし |
| `Some(false,false)` | Free Stage |
| `Some(true,false)` | Free Stage, Local Stage |
| `Some(false,true)` | Free Stage, Free Term |
| `Some(true,true)` | Free Stage, Local Stage, Free Term |

すべてのシールは Local Term を遮断する。`meet_seal` は保持集合の交わりで、`seal_projection_compose` は文脈射影の合成と一致することを示す。

### 経路のスコープ作用

`NativeBoundary.v` は根から出現箇所までの経路を時系列順の辺の列として表す。 `ContinueEdge sh` はセルの作用 `shape_action sh`、`BranchEdge sh` は恒等作用を与える。副枝はそのセルによる束縛・射影の手前で参照するためである。

辺の列 `p` の合成 `edge_path_action p` は、入口の可視性 `keep` と、経路上で導入されその出現箇所まで生き残った束縛の数 `increment` を表す。順に `p`、`q` を通る経路に対し、点ごとに

```text
run_action (edge_path_action (p ++ q)) x a
  = run_action (edge_path_action q)
               (run_action (edge_path_action p) x) a
```

が成立する。作用の等式は軸ごとの点ごとの等式で、関数外延性を公理として使わない。

局所 index `i` の由来は、入口の局所深さを `n`、合成作用の局所増分を `d` とすると、次のように分類される。

| 条件 | `local_origin` |
| --- | --- |
| `i < d` | `Introduced i`（経路内で導入された束縛。新しい順） |
| `i >= d` かつ入口の局所軸が保持され、`i-d < n` | `Inherited (i-d)`（入口の参照） |
| それ以外 | `OutOfScope` |

`surviving_binder_positions` は経路内の生き残った束縛位置を新しい順に保持する。後のシールが軸を遮断すれば、その軸のそれ以前の位置は消える。分類された `Introduced` の slot と実際の経路位置の対応も証明されている。

継続セル列 `p` については `prefix_ok p x` で各副枝のスコープを検査し、`prefix_depth p x` で継続へ渡す深さを得る。`scoped_prefix` は両方の検査が全体のスコープ検査と一致することを示す。

また、局所文脈の追加・射影・恒等を並べた `context_path` の深さは合成作用による計算と一致する（`context_path_depth`）。射影と局所・自由宣言の追加、自由カーソルのパディングとの交換則も、保持される軸と遮断される軸の場合分けで証明されている。これは文脈演算の等式であり、対応する項セルが任意の型付けについて可換であるという主張ではない。

### グレードと所属

`NativeMembership.v` はこの diamond を決定可能な半順序 `GradeOrder` の具体例とする。可視性 `Visibility` は下方閉集合で、全体・空・主下方集合・積（共通部分）・和（合併）の法則を一点ごとに証明している。全体は恒等の可視性、真の部分集合は既存の五種類の `SealMode` に一意に対応する。

`GradeFamily F := forall g, list (F g)` はグレードごとに異なる宣言型を許す。所属は `In`、局所位置は `nth_error` で表し、可視グレードの宣言とその位置は制限によって変化しない。不可視グレードのリストは空となる。拡張を制限の内側から外側に移す場合、拡張グレードが可視なら挿入を保持し、不可視なら破棄する。

具体的な `context_family C` は自由宣言についてキーつきのリスト、局所宣言について新しいものを先頭とするリストを保持する。シールによる投影と宣言族の制限は一致する。なお自由座標のカーソルは宣言リストとは別であり、スコープの深さの自由成分は存在フラグ（0/1）であって宣言数ではない。局所ステージ拡張による既存の局所項宣言の lift は `rebase_stage_family` として別扱いする。

## 3. 文脈、スコープ、代入

文脈 `Context` はステージ層と項層の組であり、各層は共通の構造を持つ:

```text
Layer A   = { free_decls : list (D * A);
              next_free : D;
              local_decls : list A }
Context   = { stages : Layer StageDecl;
              terms  : Layer tm }
StageDecl = { limiting : bool; upper : StageExpr; lowers : list StageExpr }
Domain    ::= StageDomain StageDecl | TermDomain tm
```

最新宣言は列の先頭。局所参照を検索する際は、束縛子をまたぐごとに適切な引き上げを行う。`push_local` は局所宣言を追加し、ステージの追加では既存の局所項型に含まれるステージ変数の index を引き上げる。`push_free` は次に割り当てる自由変数キーを宣言に使い、次のキーを 1 進める。`pad_ctx` は次の自由変数キーだけを進める。

`lift a amount cutoff M` は軸 `a` の局所変数の index を捕獲回避的に引き上げる。これに対応する `unlift` は部分関数。`sub_at a p d2 d4 M` は二つの局所深さを保持する代入、`sub a p k M` は指定軸のカットオフを設定する略記。`subst_free a rho M` は自由参照の置換である。

セルの副枝には入力時のカットオフを使い、継続にはセルに対応するスコープ更新を適用する。シールが対象軸を遮ると、その継続への操作を止める。これはスコープ・捕獲回避の共通規則であり、セルごとに別の代入機構を必要としない。部分演算が `Some N` を返すには構造の妥当性が必要で、型付き代入の保存・必要な全域性は別途証明されている。

### 境界を介した参照編集

`NativeBoundary.v` は、個々の出現箇所の index を直接書き換える代わりに、その参照が経路の入口に由来する場合に限って入口側の編集を適用する。`entrance` は保持されている入口参照を復元し、`at_occurrence` は入口参照を出現箇所での index に戻す。経路内部で導入された束縛は変更しない。

```text
BoundaryChange ::= KeepRef | RenameRef Ref | InsertImage tm | RejectRef
Boundary       = Axis -> Ref -> BoundaryChange
```

`boundary_raw support rho p M` は合成作用 `p` を状態に持つ共通の部分編集である。セルの継続には新しい作用を合成し、対象とする軸（`support`）がすべて遮断された時点で操作を止める。入口参照を改名する場合は経路の増分を戻し、項像を挿入する場合は `lift_image` で出現箇所の二つの局所深さに合わせて引き上げてから `splice` する。序数 offset の扱いも既存の `splice_coord` に従う。

既存演算はこの共通編集の特別な場合として、引き上げ・逆引き上げ・局所代入・自由座標移動の一致を証明済み。

```text
boundary_lift_raw a n k M     = Some (lift a n k M)
boundary_unlift a k M         = unlift a k M
boundary_sub_at a t ds dt M    = sub_at a t ds dt M
boundary_shift a z M          = shift_free a z M
```

`boundary_apply rho M` は全軸を対象に入口参照を一度に編集する実行可能な部分関数である。捕獲回避のため経路の局所増分を使うが、任意の項像や改名先がシール後にも参照可能か、適切な軸・型を持つかは別の妥当性条件を必要とする。`Some N` は一般のスコープ保存や型保存の証明書ではなく、拒否や不適合な splice、構造検査によって `None` になる場合もある。局所参照を持たない適合像への自由代入についても `boundary_free_checked_exact` が既存演算との一致を保証する。

`NativeBoundary.v` では生構文上の恒等則、自由・局所の種類を維持する改名の合成則（第一の改名に条件を課す）、改名の全域性・構造保存、および検査付き改名の合成則を証明している。さらに、ステージと項への同時編集、束縛の保護、捕獲回避、部分シールの実行例を検査する。任意の境界編集の合成則、全域性、一般のモナド則はここでは主張しない。

### 種類付き割当と文脈拡張

`NativeComprehension.v` の `Assignment := forall a : Axis, Ref -> ElementAt a` はステージ参照の像をステージ式、項参照の像を項に限定する。境界編集 `assignment_apply` はこの割当を捕獲回避的に実行する。局所拡張に対して `assignment_extend` は新しい index 0 の像を指定し、旧参照は index をずらす。`assignment_forget` は逆に最新参照を除いた割当を取り出す。

`assignment_newest` と `assignment_forget` の組による割当の分解・再構成は一点ごとの等式で成立する。`NativeComprehension.v` は `assignment_apply (assignment_forget a rho) M = assignment_apply rho (lift a 1 0 M)` を証明し、拡張割当に対するβ則も得る。いずれも部分関数の等式であり、任意の像による編集の成功や型保存を意味しない。


### 型付き割当の内包則

`NativeTypedAssignment.v` は、整形式な C と D、および種類付き割当 `rho` に対し、C の各宣言参照の像が再添字付けされた宣言域に D で所属することを `TypedAssignment C D rho` と定める。整形式な局所拡張 C.d では次が成立する（d の種類 a はステージ・項のいずれでもよい）。

```text
TypedAssignment (C.d) D rho
  <-> TypedAssignment C D (assignment_forget a rho)
      /\ exists e,
          assignment_domain (assignment_forget a rho) a d = Some e
          /\ Member D a e (assignment_newest a rho)
```

対形成・分解・一意性は点ごとの割当等式で成立する。射影と所属要素による切断も型付き割当であり、`ReindexStep` の各生成子がこの割当表現から実行できることを証明している。ただしこの条件だけから任意の型付き割当の型保存を導くことはできない（以下の反例）。

自由拡張についてはキー生成器の状態を保存し、同じ宣言族でもパディングによって次の自由変数のキーが変わることを回帰例で確認している。

### シールと割当の整合性

型付き割当の条件は全体の文脈での像の所属を要求するだけで、シールの下でその所属が残ることを保証しない。例えば、自由項変数を同じ型の局所項変数へ写す割当と、自由項変数を保持し局所項変数を破棄するシールを考える。シール下の元の自由参照は型付けできるが、その編集結果の局所参照はスコープ外になり、いかなる型も付かない。`NativeTypedAssignment.unrestricted_typed_assignment_fails_seal_transport` はこの反例を機械的に証明する。

`SealCompatibleAssignment C D rho` は、全体の `TypedAssignment C D rho` に加え、全てのシールで射影した文脈の組において同じ割当が型付きとなることを要求する。恒等・射影・所属要素による切断・シールの忘却はこの条件を満たす。`ReindexPath` はこの条件を満たす割当の列として実行できる。また `NativeAssignmentBinder.seal_assignment_typing` と `seal_assignment_check` は、任意のシール整合的な割当について型付け・検査を保存する。

シール整合割当について、実際に宣言検索できる参照の像は、その参照のグレード以下の文脈だけでスコープ整合する（`seal_compatible_declared_support`）。生の自由参照のスコープ判定は種類の可視性しか検査せず、キーの宣言存在までは保証しない。このため、生構文全体に対するスコープ保存には `GradeScopedAssignment` または明示的な参照の宣言範囲条件を用いる。

ステージについては任意の `TypedAssignment` から共通の評価の引き戻しを構成できる（`typed_assignment_stage_action`）。すべての境界値を同じ引き戻しで評価し、ステージの所属・形成・大小関係が保存される。任意の項型判断の輸送定理とは区別する。


独立に、`NativeGradeScopedAssignment.v` の `GradeScopedAssignment x y rho` は、生構文で参照可能な各ポートの像が、その参照のグレード以下のターゲットスコープに収まることを要求する。宣言済みの参照だけでなく、生スコープで許される参照全てが対象となる。この条件から、スコープ内の任意の項の編集成功とスコープ保存、シールによる制限への閉性が従う。二つのこのような割当について各像を順に編集した合成像も条件を満たす。像の合成閉性に加え、`grade_assignment_fusion` はグレード整合的な二つの割当の下で、任意のスコープ内の項の同時編集が合成像による編集と一致することを証明する。型付き項の自由キーは実際に宣言されるため、`seal_compatible_scope_typed` により、未宣言の自由キーへの既定像で割当を補完することで生スコープ保存も得る。束縛下の割当と切断の交換則・並列簡約保存・累積性保存をこの合成則から導き、共通型判断移送を用いて一般のシール整合割当の型保存を証明した。

## 4. 序数ステージ意味論

`ord_w2 = (ord_tier : nat, ord_fin : nat)` は `ω * tier + fin`、すなわち ω² 未満の序数を表す。順序は辞書式、`ord_add` は有限部に自然数を加算する。`ord_lt a b` は `ord_le (ord_add a 1) b`。極限序数は tier ≥ 1 かつ fin = 0。

自由ステージの評価 `F : D -> ord_w2`、局所ステージの評価 `B : nat -> ord_w2` に対し:

- `eval_stage F B s`: 基底の序数・参照の値に offset を加える。
- `sat_decl F B v d`: 各下界より厳密に大きく、上界より厳密に小さい値 `v` であり、`limiting` が真なら極限序数でもある。
- `ValidStageVal C F B`: 文脈の参照可能なステージ宣言を評価が満たす。

`StageWf` はスコープと宣言への参照を検査し、`StageDeclWf` は宣言内の全境界を検査する。以下の意味論的判断は、対応するスコープ条件に加えて、**すべての有効な評価**についての条件を課す。

| 判断 | 意味 |
| --- | --- |
| `Inhabited C d` | 各有効評価において宣言 `d` を満たす値が存在 |
| `StageIn C s d` | `s` の評価値が宣言 `d` を満たす |
| `StageLe C s t`, `StageLt C s t` | 非厳密・厳密な序数順序 |

整形式文脈には有効評価が存在する（`wfctx_stage_val_inhabited`）。したがってステージ順序は文脈が矛盾しているために自動的に成立するものではない。これらの側条件は `NativeStageDecision.v` で決定可能性を証明済み。

## 5. 簡約と変換

`Step M N` は論理的な並列簡約。ヘッドは恒等、副枝と継続は再帰的に並列簡約し、セル境界では次のいずれかを選ぶ。

1. 簡約済みの副枝・継続を保ってセルを残す。
2. シールを消去する。
3. 適用セルと対応する同じ種類の λ 束縛セル（途中のシールは読み飛ばせる）から β 簡約し、簡約済み引数を本体へ代入する。

構造・スコープの側条件も必要である。 `Steps` は反射推移閉包、`Conv M N` は生構文妥当性と共通還元先の存在を要求する。

強正規化には反射的な `Step` をそのまま使わず、`NativeStrictReduction.v` の `Contract1` を使う。これは β、シール消去、継続または一つの副枝における実際の一縮約であり、自己ループとなる縮約も除外しない。`ContractSN` はその accessibility。`ContractSteps` は反射推移閉包であり、`Step` は有限個の真正縮約へ逐次化できる。

`develop` は完全並列展開、`op_step` は操作的なシール処理を含む部分関数である。論理的な簡約の定理を、任意の生構文における `op_step` の全域性と混同しない。

## 6. 型判断

`WfCtx`、`Check`、`HasType` は相互帰納的。部分的なドメイン情報を `Domain` 上の共通判断 `Check C d q` として扱う。

`Query = StageExpr + tm` の意味:

| ドメイン | `inl s`（形成） | `inr P`（引数） |
| --- | --- | --- |
| `StageDomain d` | `s = upper d` かつ `Inhabited C d` | `P = stage t` かつ `StageIn C t d` |
| `TermDomain A` | `HasType C A (univ s)` | `HasType C P A` |

`WfCtx` は空文脈、局所宣言の追加、自由宣言の追加とパディングの 3 規則。自由宣言追加時には局所深さが両軸とも 0 でなければならない。

`HasType` は次の 6 規則。

| 規則 | 内容 |
| --- | --- |
| `h_head` | 整形式文脈で項変数の検索、または `StageLt C s t` による `univ s : univ t` |
| `h_lam` | 共通ドメインを検査し、束縛後の本体型と本体を検査して λ に対応する Π型を与える |
| `h_pi` | ドメインの形成ランクが外部宇宙ランク以下で、束縛後の本体がその宇宙（ステージ束縛なら引き上げ済み）に属する |
| `h_elim` | Π型の関数と適合する引数から、ドメインの軸で代入した余域型を得る |
| `h_seal` | 射影された文脈で期待型の妥当性と項の型付けを検査し、外側の文脈でシール付き項に同じ型を与える |
| `ty_cumul` | `HasType C M A`、`Cumul C A B`、`HasType C B (univ s)` から `HasType C M B` |

ステージ原子はドメイン検査用であり、単独の `HasType` ヘッドにはならない。

`Cumul C A B` は (i) `Conv A B`、または (ii) `A` が宇宙 `univ s` と変換可能、`StageLe C s t`、`univ t` と `B` が変換可能、のいずれか。Π内の共変累積性は追加されていない。

`DefEq C M N T` は `eq_conv`（型付き変換）、`eq_trans`、`eq_cumul`、`eq_eta_dir`（Π型のη展開、両方向）、`eq_frame`（スコープを考慮した型付き合同）の 5 規則。ηは `Conv` に加えず、型付き等式の層に留める。

### 共通の型判断移送

`NativeTypingTransport.v` は、状態付きの項・ランク・ステージ宣言への作用、束縛下の状態更新、文脈間の関係に関する局所保存則を `TypingTransportLaws` にまとめる。この条件を満たす作用は、一つの相互帰納法により `Check` と `HasType` を保存する。項を変更しない文脈変換には `IdentityTransportLaws` という小さいアダプタを用いる。項・ステージの弱化、文脈埋込、文脈変換、項・ステージの代入の六つの証明に加えて、一般のシール整合割当にもこの共通帰納法を使用している。共通モジュールは判断核だけに依存し、個々の移送証明への逆依存を持たない。ネイティブの同軸・異軸 lift の交換則も `NativeLiftAlgebra.v` で直接示す。局所保存則のアダプタは引き続き必要であり、証明全体の行数削減やシール整合性のない任意の割当への適用を保証する抽象化ではない。

### 形成と所属から見た型判断

`NativeMembership.v` は `DomainAt Stage = StageDecl`、`ElementAt Stage = StageExpr`、`DomainAt Term = ElementAt Term = tm` とする種類付きのインターフェースを与える。

- `Formation C a d s` は元の `Check C (pack_domain a d) (inl s)` と同値。
- `Member C a d p` は `Check C (pack_domain a d) (inr (pack_element a p))` と同値。

`DeclarationExtension` は形成された宣言の拡張を証拠付きで扱い、自由拡張の空局所文脈とパディングの条件を保持する。生成変数は拡張後の適切に引き上げた宣言に所属する。保存宣言の局所位置 `i` に対する所属は宣言を `S i` 回引き上げたものを用いる（`local_declaration_member`）。自由参照の検索成功はキー付き宣言の所属と参照の所属をともに与える。可視局所グレードではシールによる射影後にも同じ局所位置を保ち、対応する所属を得る。

ステージ宣言の形成は、各評価ごとに区間内の値が存在することを意味する。一方、所属には全評価に共通する一つの構文的ステージ式が必要である。この区別は `NativeMembershipRegression.v` で検証している。二つの独立な自由ステージ `x,y < ω` の双方より大きく `ω` 未満の区間は各評価で非空だが、その要求をすべての評価について満たす単一のステージ式はない。

`NativeStageValuation.v` はステージ式の変換に必要な整形式性と、一つの共通評価の引き戻しをまとめる。形成・所属・順序の保存と作用の合成をそこから導く。`NativeMembershipTransport.v` は型付きの拡張への射影（式を lift）、所属要素による切断（式へ代入）、シールの外側への忘却から生成される `ReindexPath` について、型付け・検査・所属・形成の保存を証明する。生成変数の所属と、射影に続けて切断を適用した際のβ則が成立する。任意の種類付き割当がこれらの型付き経路を与えるという主張ではない。

### 型付き一穴フレーム列の合成

`NativeFrameAlgebra.v` は `EqFrame`（セルの継続または単一の項副枝に穴を持つ）を外側から内側へ列として並べる。`plug_frames fs M` は内側の穴に `M` を入れ、`frame_path_ctx fs C` は外側の文脈から穴の文脈へ、各フレームの文脈遷移を順に実行する。

```text
plug_frames (fs ++ gs) M = plug_frames fs (plug_frames gs M)
frame_path_ctx (fs ++ gs) C =
  bind_opt (frame_path_ctx fs C) (frame_path_ctx gs)
```

`TypedFramePath C fs E M N U T` は、穴に入れる二項 `M,N` が文脈 `E` で共通型 `U` を持ち、各フレームを埋めた二項もその外側で共通の型を持つことを証拠として記録する。各段階の比較型の形成も要求する。したがって、構文上のフレーム列を合成できることだけから、型付き等式の合同が従うわけではない。

この型付き関係について、接続する文脈・型・二項が一致する場合の列の合成と、任意の位置での分解を証明した。`DefEq E M N U` と整形式な型付きフレーム列から、`DefEq C (plug_frames fs M) (plug_frames fs N) T` が従う。`Contract1` と `ContractSteps` のフレーム合同、およびスコープ側条件付きの `Step` と `Steps` の合同も得られる。フレームの任意の分散性や圏論的普遍性を前提とするものではない。

## 7. 公開仕様と証明実装

上記のネイティブ構文と判断が利用者向けの唯一の核である。旧数値表現とその変換橋は廃止した。メタ理論もネイティブの経路・境界・割当の代数から直接証明し、別の内部構文や型判断は置かない。

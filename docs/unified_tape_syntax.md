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

## 7. 公開仕様と証明実装

上記のネイティブ構文と判断が利用者向けの唯一の核である。内部の補助表現・証明移送は実装の補助であり、新しい項を構成・型付け・簡約するために利用者が参照する必要はない。

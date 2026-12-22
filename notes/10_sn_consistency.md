# Strong normalization and consistency

## 真正縮約

`NativeStrictReduction.v` は反射的な `Step` と違い、真正の一段縮約
`Contract1`（β、シール消去、継続・任意の副枝の縮約）を定義する。
`ContractSN M := Acc (fun N M => Contract1 M N) M`。
型無し構文の Ω は実際に自分自身へ縮約できるため、単なる前後の構文の
不等性では縮約を定義しない。これは型付きSNの反例ではない。
`parallel_sequentializes` で元の並列簡約を有限個の真正縮約に逐次化し、
逆方向は適切なスコープの下で成立する。`NativeContractEnumeration.v`
で真正縮約の有限な後続項列挙と正規性の決定を証明する。

## 無矛盾性

`NativeConsistency.v` の `native_false_is_type` と
`native_false_uninhabited` は `Π(A : U₁). A` が `U₂` に属する
整形式な型でありながら、空文脈では項を持たないことを証明する。
一般の正のリテラル序数 i について同じ命題 `Π(A : U_i). A` が成立する。
これは仮にその型の項があれば `U₀ : U_i` を適用して `U₀` の項を得る、
という先に証明した `native_type0_consistency` からの帰結である。
また、意味環境を持つ文脈やステージ宣言のみの整形式文脈では同じ
偽型・最下位宇宙の非可住性を示し、空文脈で偽型を比較型とする
`DefEq` も存在しない。

## 通常の依存型理論

`SurfaceStrongNormalization.v` の一段 β 縮約は束縛下および注釈内の
縮約を含む。`SurfaceOpenSubstitution.v` は開いた同時代入が真正縮約を
保存し、強正規化性を反映することを証明する。
`SurfaceStrongReducibility.v` は中立正規型、SN を満たす変換展開、
階層化された候補の整合性と CR1–CR3 を与える。
`SurfaceStrongFundamental.v` では意味的な型の代表元を β 変換可能な
型として扱い、型の妥当性や subject reduction を仮定する循環を避ける。
次の定理は任意の well-typed de Bruijn 文脈に対して成立する。

```coq
Theorem surface_strong_normalization G M T :
  Surface.HasType G M T -> SN M.
```

## ネイティブ体系

弱頭 canonicity の旧候補は逆向き簡約により発散する捨て引数を許容する。
`NativeWeakCandidatesNotSN.v` はこの事実を**型なし項**で具体的に
証明した（さらに当該項がどの文脈でも型付けできないことを証明）。
したがって弱頭候補をそのままSN性へ読み替えることはできない。

- `NativeStrongNormalization.v`：両軸の真正縮約 SN、セルの副枝・継続の
  SN の合成・反映、CR1–CR3、開いた中立変数による候補の非空性、
  依存積候補、発散する引数を隠さない β 展開。シール越しの shortcut
  β と直接縮約との accessibility 同値性。
- `NativeSNSubstitution.v`：局所自由な代入像について、真正直接縮約の
  保存と、その代入・反復閉包からの SN 反映（両軸とシールを含む）。
- `NativeSNArgCoherence.v`：縮約する引数による余域の変換保存。
- `NativeSNInterpretation.v`：ω² 序数で階層化した開項の強い候補
  `SNRedTyAt`、中立正規型、SN を伴う変換、階層をまたいだ整合性、
  候補所属からの SN。
- `NativeOpenClosure.v` / `NativeOpenEnvironment.v`：自由な項変数を
  中立代入像として用いる閉包・変換・意味環境の法則（元の文脈は
  自由宣言を含まない）。
- `NativeSNRules.v` / `NativeSNFundamental.v`：項・ステージ両軸の
  意味的Π導入と除去、シール、累積、全11規則の相互帰納。適用の場合は
  余域の実際の閉包と β 変換可能な候補型の代表元を用いる。
  局所文脈の任意の宣言は意味環境で解釈できる（項宣言には中立変数、
  ステージ宣言には有効な値を割り当てる）。

```coq
Theorem native_strong_normalization_nofree C M T :
  NoFree C -> HasType C M T -> ContractSN M.
Theorem native_closed_strong_normalization sf tf M T :
  HasType (emp_ctx sf tf) M T -> ContractSN M.
```

`native_closed_strict_parallel_sn` により非反射的な並列簡約も強正規化し、
`native_closed_head_eval_terminates` は決定的弱頭評価に十分な燃料が
存在することを保証する。

第1段階では自由宣言を含むネイティブ文脈一般への拡張は別の課題だった。
`NativeFreeStageClosure.v` で自由ステージをリテラル値へ代入する
総性・スコープ保存を証明したものの、任意の自由文脈の型付きSNを
この定理と混同しない。


## 任意のネイティブ文脈への拡張（完成）

`NativeFreeTermEnvironment.v` と補助モジュールは、自由な項宣言の
型の解釈を意味環境に追加した。自由項変数は中立変数として候補に属し、
自由宣言・局所宣言の拡張やシール射影を保つ。
`NativeFreeTermSN{Def,Introduction,Fundamental}.v` で全11規則の相互帰納を
この意味環境に対して実行し、自由ステージ宣言がない任意の文脈
（自由項宣言を含む）で SN を証明した。

`NativeFreeStageEvaluation.v` は、固定されたステージ評価 F に従い
自由ステージを序数リテラルに変換する全域の構造的写像を定義する。
局所引き上げ・代入、スコープ、並列簡約・変換の保存に加え、
真正な一縮約（シール越しβ shortcut は直接縮約に分解）を保存するので、
評価後の項の強正規化性を元の項へ反映できる。

`NativeFreeStageTyping.v` では整形式文脈に存在する有効ステージ評価を
固定し、自由ステージ宣言を消して全宣言のステージ表現をリテラルに
評価した文脈へ、元の型付けを移送する。文脈のカーソル、自由項宣言、
局所の両軸、シール射影、ステージ区間充足・順序・累積を扱う。

両者を `NativeSNFull.v` で合成し、最終的に以下の無条件定理を得た。

```coq
Theorem native_strong_normalization C M T :
  HasType C M T -> ContractSN M.
```

追加の仮定、自由宣言に関する制限、外部評価入力はない。F は
整形式文脈のステージ評価の存在定理により内部で選ぶ。

さらに次の系も証明した。

- `native_no_infinite_reduction`：任意の型付き項から始まる真正縮約の
  無限列は存在しない。
- `native_strict_parallel_normalization`：前後が異なる並列簡約の SN。
- `native_typed_no_self_contraction`：型付き項に真正の自己縮約はない。
- `native_head_eval_terminates`：決定的弱頭評価器に十分な燃料が存在。
- `contract_eval`：真正縮約の有限な後続列挙を使う決定的な全正規化器。
  `native_full_eval_terminates` で任意の型付き項に成功する燃料が
  存在し、`contract_eval_sound` で成功時の縮約列と全正規性を保証する。
- `native_full_normal_form` と `native_unique_full_normal_form`：
  真正縮約による全正規形の存在および合流性を用いた一意性。

ここで証明した SN は真正のβ縮約・シール消去とそのすべての文脈閉包の
関係 `Contract1` に関するものであり、反射的な `Step` 自体の accessibility
ではない。既存の型付けにおける変換は β 系で、別の型付き等式
`DefEq` のη拡張を縮約として追加していない。
一般の subject reduction はここでは独立の未主張定理であり、SN 証明は
それを前提にしていない。無矛盾性は本ノート前半の明示的な
偽型の非可住性として独立に成立する。

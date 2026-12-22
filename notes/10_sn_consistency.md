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

自由宣言を含むネイティブ文脈一般への拡張は、この時点では別の課題。
`NativeFreeStageClosure.v` で自由ステージをリテラル値へ代入する
総性・スコープ保存を証明したものの、任意の自由文脈の型付きSNを
この定理と混同しない。

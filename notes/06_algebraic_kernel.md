# 06. 順序イデアルとアフィン作用による正規セル

基準コミット: `7b9a5908ef0ba225518ca042cec5b267a8baae700fc097dcd0abad1c79d92398`。
旧数値核は変更せず、参照実装と証明資産として保持する。新しい利用入口は `AlgebraicSyntax` / `AlgebraicKernel`。

## 非パッキング化

`Cell T` は `Shape` と `list T` の2フィールド。形状は Seal、Positive、Negative の3種類。正セルのみロールを持ち、ステージ束縛のみ limit を持つ。
`SealMode = option (bool * bool)` は菱形順序の五つの真の順序イデアルを表現し、全域（第六のイデアル）は能動セルの恒等射影としてのみ使う。
`seal_ideal_exact` は任意の真の下方閉マスクに対する表現の存在・一意性を点ごとの等式で証明する。形状の濃度は 5 + (2+1)×2 + 2 = 13 で、整数コードは与えない。

`ScopeAction A` は任意軸集合 A に対するマスクと加算量。作用・合成・恒等・点ごとの結合律を定義し、関数外延性の公理なしで証明する。
菱形4軸は `Free Stage`, `Local Stage`, `Free Term`, `Local Term`。作用はそれぞれ mask による射影、正セルの局所深さの伸長、負セルの恒等作用である。符号付き電荷は簡約用であり、スコープの負の深さ更新とはしない。シールの合成はイデアルの meet に一致する。

原子座標は `Ref = FVar D | BVar nat`、`StageBase = Ordinal nat | StageVar Ref`、`StageExpr = StageBase × nat` を共有し、ステージ原子・宇宙・項変数の直和にする。項変数にはオフセットや無関係なソート・軸が存在しない。
文脈は `Context = Layer StageDecl × Layer tm`、各 Layer は自由宣言、自由座標の次の位置、局所宣言の3要素。局所深さをリスト長から導く。ステージ束縛で局所項型を引き上げる依存性を維持する。

## 直接実装と参照カーネルの再利用

- ネイティブの `scoped` はスコープ作用で継続の文脈を更新し、副枝を同じ外部スコープで検査する。任意の深さ・任意の代数的テープに対して旧 H_scoped のゼロ条件と同値。
- `lift` は局所参照上の直接の演算であり、能動・遮断の判定は Shape の導出した作用を使う。両軸の旧 lift と任意の代数的テープ上で可換。
- `Step` は二つのコンストラクタ（葉・セル）。簡約後セルの Shape は元の Shape から直接構成され、same_header の比較がそもそも不要。side_ok はネイティブの scoped を用い、peel は Seal と対応する Lambda のパターンマッチで定義。非連鎖 β の元テープと簡約後の二つの発火条件を維持する。`Steps` もネイティブな反射推移閉包。
- `HasType`、`DefEq`、`Cumul` は旧判断への移送で定義し、六つの型付け構成・文脈拡張を新構文のインターフェースから使える。旧核の型付けの証明を捨てずに利用する。
- `unlift`、`sub_at`、`sub`、`subst_free`、`develop`、`op_step` は旧実装の計算結果を checked import する移送演算。新しい原始構文への完全な独立再実装ではない。結果が構造的に不正な場合は None を返し、無言で別の値に正規化しない。任意の自由代入のスコープ保存を主張しない（構造的妥当性とスコープ妥当性は別の条件）。型保存性や無仮定の η 型付けも新たに主張しない。

## 同値性と検証

- `header_arity_equiv`、`read_erase`、`erase_read`、`checked_import_exact`：代数的テープと構造的に妥当な数値テープの往復。read は内部の全関数であり、外部入力は checked import を使う。不正な旧生構文との全域の同型ではない。
- `scoped_equiv`、`lift_erase`、`project_ctx_erase`、`push_local_erase`、`push_free_erase`、`side_ok_equiv`：スコープ・引き上げ・文脈操作の可換性。
- `step_equiv`、`steps_equiv`、`algebraic_confluence`、`algebraic_conv_equiv`：新旧の簡約・変換・合流性。
- Issue #1 の S を新構文から独立に組み立て、型付けと二つの経路を検証。単純な β はネイティブ Step 規則から導出する。無効な第六シールと不正座標のインポート拒否も検査。

今後、依存ペイロード（シールは unit、ステージ束縛は上限＋下限リスト、他は単一の副枝）は独立した精密化として追加可能。現段階では list を保ち、依存等式の輸送を避けつつ arity_ok を検査する。

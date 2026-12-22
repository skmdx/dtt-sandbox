# 型保存・決定手続きの検証

## 完了した定理

カーネルの構文・型判断・簡約規則は変更していない。以下はすべて
既存のネイティブ判断についての定理であり、追加公理を要求しない。

```coq
Theorem native_subject_reduction C M T N :
  HasType C M T -> Step M N -> HasType C N T.
Theorem native_subject_reduction_steps C M T N :
  HasType C M T -> Steps M N -> HasType C N T.
```

`NativeSubjectReduction.v` は任意の自由・局所の項/ステージ文脈の型保存を証明する。
真の一縮約 `Contract1`、その推移反射閉包、並列簡約 `Step` とその閉包
`Steps` をすべて扱う。β・シール消去・束縛下・注釈内の縮約を含む。
型の妥当性 `native_type_validity_proven` は
`HasType C M T -> exists s, HasType C T (univ s)` を与える。

証明の依存関係:

* 型付き弱化を両軸の任意のカットオフに一般化し、シール射影の整形式性を証明。
* 局所宣言を変換可能な型で置換する文脈変換、および元の参照番号を保つ文脈埋込。
* 項代入は二つの局所深さを追う `TermSubCtx` により、ステージ代入は
  `StageSlice` の評価引き戻しと `StageSubContext` により保存を証明。
* 代入の変換・並列簡約との交換、宇宙の一様な上界、Π・λの構文的反転を証明。
* これらから型妥当性と型保存の相互の依存を解消し、未解消の仮定を残さない。

## 決定可能性の証明済み範囲

- `NativeDifferenceLogic.v`: 自然数上の差分論理に対する構成的な量化消去。
  各原子の真偽が変化する境界を列挙し、任意の証人をそれ以下の最大の非負境界に
  移しても式の真偽が変わらないことを証明した。
- `NativeStageDecision.v`: ω² のステージ順序、所属、区間の非空性、
  整形式性の Boolean 判定器と完全な反映定理。任意の文脈で成立する。
- `NativeConversionDecision.v`: 強正規化の accessibility を使った
  燃料不要の正規化器と、型付き項の `Conv` および `Cumul` の決定。
  `native_cumul_dec_certified` はステージ順序オラクルも内部で解消する。
- `NativeTypingCertificates.v`: 既存の核の WfCtx/Check/HasType
  の有限導出証明書を検査し、その健全性・完全性を証明。変換の証明書は
  共通還元先と二本の有限縮約列であり、不正な入力の正規化を必要としない。
- `NativeCertificateEnumeration.v`: 有限証明書の網羅列挙による型判断の
  半決定可能性。型付きなら十分大きい探索予算で必ず受理し、
  受理したなら型付きであることを証明。
- `NativeFormationDecision.v`: 宇宙・変数・両軸Πからなる形成構文について
  型検査を決定可能にした。さらにλ、両軸の中立適用を含む任意の正規項に
  拡張し、構文解析の完全性を証明した。
  `native_raw_normal_check_dec` は整形式な期待型に対する実際の
  `HasType` の成立・不成立を決定し、`native_raw_normal_univ_dec` は
  整形式文脈と正規な被検査項から指定宇宙への型付けを決定する。
  中立項の主型推論 `native_neutral_synth` も証明済み。
  `NativeNormalValidityDecision.native_raw_normal_both_dec` は文脈の整形式性と
  被検査項・期待型の正規性だけを前提に、期待型の妥当性も決定することで
  任意の正規項・正規型の組の型検査を決定する。
- `NativeRankSkeleton.v`: 具体的な序数tier・有限offsetを消去する
  skeleton と、正しくスコープされた項の全一縮約の列挙が可換。
  同一skeletonを持つ生整形式項の強正規化は互いに同値であり、
  型付け可能な一つのランク割当てが存在すればそのskeleton全体の正規化が終了する。
  これは記号的ランクを保った型スキームの正規化の基礎となる。
- `NativeSymbolicDifferenceLogic.v`: 線形な記号的offsetを保ったまま
  評価変数を消去する。具体的なランク割当てによる特殊化と量化消去が可換で、
  消去後の式には評価変数が残らないことを証明した。残るメタ変数の整数線形
  制約の充足性判定と、型スキーム生成との接続は未実装。
- `NativeSymbolicStageDecision.v`: 基底を固定した参照、または記号的tierを
  持つ序数、および線形offsetを持つステージ式に対する `StageLe` /
  `StageLt` を、具体化と一致するメタパラメータだけの式へ変換する。
- `NativeStageContextDecision.v`: 項変数宣言がない任意の文脈の `WfCtx`
  を決定する。局所ステージと自由ステージの両方、任意のカーソルと
  自由宣言間のパディングを扱う。
  `NativeFreeContextPop.free_ctx_pop_iff` は自由ステージ・自由項が混在する
  文脈の整形式性を直前の宣言を一つ取り除く有限探索へ還元する。
  混合局所文脈を含む全決定手続きは未完成。
- `NativeLinearFeasibility.v`: 整数線形不等式の二進桁による残差遷移が
  元の不等式と同値であること、残差が一様な有限範囲に収まること、および
  有限状態グラフの到達可能性が構成的に決定可能であることを証明。
  線形式・Boolean式全体から有限状態グラフを生成する最後の接続は未証明。

## 一般の型検査が残る理由

一般の `HasType C M T` の全決定手続き（否定でも有限停止）は未証明である。
証明書を与えた場合の検査、正の半決定、既に型付きの項同士の変換、
任意の正規項の完全な型検査は別の結果と区別する。

`NativeSubjectReductionRegression.no_principal_cumulative_type` は
`λ(x : U₁). U₀` に `Π(x : U₁). U₁` と `Π(x : U₁). U₂` が付くが、
両方に累積できる一つの主型は存在しないことを機械検証している。
累積性はΠの内部に共変ではないので、通常の「唯一の主型を推論し
期待型と比較する」アルゴリズムは完全でない。これは決定不能性や
型保存の反例ではない。

次の課題は、有限個のステージ基底候補と数値ランク変数を持つ
型スキームを有限に生成し、制約付き正規化と型検査の健全性・完全性を
証明することである。具体的ランクでの量化消去は完成したが、未知の
tier/offsetを含む制約に対しては一般の線形整数算術または小モデル補題を
追加する必要がある。ただしステージ引数が明示された入力であるため、未知のoffsetに
加わる値が具体的な定数であることを利用すれば差分制約の範囲に
還元できる可能性もある。いずれにしても有限な型スキームの生成と
制約の完全な判定が必要である。制約を満たすランク割当てが存在すれば、
rank skeletonの定理により正規化の終了性を利用できる。

なお `DefEq` は型付きηを追加しているので、β・シールによる `Conv`
の決定定理をそのまま `DefEq` に適用することはできない。

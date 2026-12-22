# dtt-sandbox — ステージ変数を持つ依存型理論

項変数とステージ変数、区間制約付きの序数ステージを扱う依存型理論の Rocq 形式化です。構文は束縛・適用・文脈制限の共通セル列で表します。

## 仕様と読み方

- [ネイティブ構文・判断核の仕様](docs/unified_tape_syntax.md): 現行体系の正本。三種類のセル形状、スコープ作用、代入、簡約、ステージ意味論、型判断を説明します。
- [通常の依存型理論からの elaboration](docs/surface_elaboration.md): de Bruijn index を用いる通常の λΠ 計算の埋め込みと実行例。
- [メタ理論と決定手続き](docs/metatheory.md): 機械検証済みの定理、その正確な前提、および残る課題。

## 検証済みの性質

| 性質 | 証明済みの範囲 |
| --- | --- |
| 合流性 | ネイティブの並列簡約 |
| Canonicity | 空文脈で型付き項が弱頭標準形へ到達。宇宙・Π型ごとの標準形 |
| 強正規化 | 自由・局所の項変数・ステージ変数と文脈制限を含む任意の型付き項 |
| 無矛盾性 | 最下位宇宙の非可住性、体系内部の空型の存在 |
| 経路・境界・フレーム代数 | スコープ経路の合成、参照の由来と境界編集、型付きフレーム列の合同 |
| 所属・文脈拡張 | グレード付き所属と射影、形成・所属判断の既存核との同値、型付き再添字付けと生成変数 |
| 型保存 | 型付き代入、型妥当性、真の縮約・並列簡約とその閉包。弱化・文脈変換・埋込・代入の共通型判断移送 |
| 割当の可視性 | グレード整合的な割当のスコープ保存・像の合成閉性、シールに整合的な生成再添字付け（任意の型付き割当の型保存は反例あり） |
| 決定手続き | ステージ側条件、型付き項の変換・累積性、整形式文脈での正規項・正規型の型検査、ステージ宣言のみの文脈整形式性 |
| 証明書検査 | 文脈・引数・型判断の有限導出証明書の検査と半決定可能性 |

一般の生構文に対する型検査の全決定可能性、混合文脈の整形式性の全決定手続き、型付きηを含む `DefEq` の決定可能性は未証明です。決定不能と証明したわけではありません。

## ソースの入口

| ファイル | 内容 |
| --- | --- |
| [AlgebraicScope.v](theories/AlgebraicScope.v) | 変数の種類、スコープ更新、文脈制限とセル形状 |
| [AlgebraicSyntax.v](theories/AlgebraicSyntax.v) | 代数的構文・文脈と共通テープ走査 |
| [AlgebraicKernel.v](theories/AlgebraicKernel.v) | ネイティブの代入・簡約・型判断・定義的等式 |
| [NativeScopePath.v](theories/NativeScopePath.v) | 経路のスコープ作用・参照の由来・文脈射影と拡張の代数 |
| [NativeBoundary.v](theories/NativeBoundary.v) | 経路入口の参照編集と既存の引き上げ・代入・自由変数移動との一致 |
| [NativeBoundaryLaws.v](theories/NativeBoundaryLaws.v) | 境界編集の恒等・改名合成則、同時編集と捕獲回避の回帰例 |
| [NativeGradeAlgebra.v](theories/NativeGradeAlgebra.v) | 半順序上の可視性とグレード付き宣言族、既存文脈の射影・拡張との一致 |
| [NativeMembership.v](theories/NativeMembership.v), [NativeMembershipRegression.v](theories/NativeMembershipRegression.v) | 種類付き形成・所属、宣言の引き戻し、形成と一様な要素存在の区別 |
| [NativeComprehension.v](theories/NativeComprehension.v), [NativeAssignmentNaturality.v](theories/NativeAssignmentNaturality.v) | 種類付き参照割当と文脈拡張の分解、射影と切断の自然性・β則 |
| [NativeStageMembershipAction.v](theories/NativeStageMembershipAction.v), [NativeMembershipTransport.v](theories/NativeMembershipTransport.v) | ステージ評価の引き戻しと型付き再添字付けの生成子、所属・形成の保存 |
| [NativeTypedAssignment.v](theories/NativeTypedAssignment.v) | 宣言された変数の型付き割当、局所文脈内包の分解・対形成・一意性 |
| [NativeTypingTransport.v](theories/NativeTypingTransport.v), [NativeLiftAlgebra.v](theories/NativeLiftAlgebra.v) | 局所移送則からの共通型判断移送、両軸の引き上げ交換則 |
| [NativeGradeScopedAssignment.v](theories/NativeGradeScopedAssignment.v), [NativeSealAssignment.v](theories/NativeSealAssignment.v) | グレード整合的な像のスコープ保存、型付き割当のシール反例、シール整合的な生成経路 |
| [NativeSealSupport.v](theories/NativeSealSupport.v), [NativeAssignmentStageAction.v](theories/NativeAssignmentStageAction.v) | シール整合割当の宣言像のグレード制約、任意の型付き割当によるステージ所属・形成・順序の保存 |
| [NativeFrameAlgebra.v](theories/NativeFrameAlgebra.v) | 型付き一穴フレーム列の合成・分解・等式と簡約の合同 |
| [NativeScopeOperations.v](theories/NativeScopeOperations.v), [NativeReductionScope.v](theories/NativeReductionScope.v) | ネイティブの代入・簡約のスコープ保存（内部表現非依存） |
| [SurfaceDTT.v](theories/SurfaceDTT.v), [SurfaceElaboration.v](theories/SurfaceElaboration.v) | 通常の λΠ 計算と埋め込み |
| [NativeCanonicityFull.v](theories/NativeCanonicityFull.v), [NativeSNFull.v](theories/NativeSNFull.v), [NativeConsistency.v](theories/NativeConsistency.v) | 正規化と無矛盾性 |
| [NativeSubjectReduction.v](theories/NativeSubjectReduction.v) | 型保存と型妥当性 |
| [NativeStageDecision.v](theories/NativeStageDecision.v), [NativeConversionDecision.v](theories/NativeConversionDecision.v), [NativeNormalValidityDecision.v](theories/NativeNormalValidityDecision.v) | 決定手続き |
| [NativeTypingCertificates.v](theories/NativeTypingCertificates.v), [NativeCertificateEnumeration.v](theories/NativeCertificateEnumeration.v) | 証明書検査・網羅列挙 |

公開仕様と実行の入口はネイティブの代数的定義です。合流性・代入代数などの既存証明に必要な [内部表現](theories/Internal) は証明専用であり、第二の公開構文・型判断核ではありません。

## ビルド

Rocq 9.1.1 と標準ライブラリが利用できる環境で、リポジトリのルートから:

```sh
rocq makefile -f _CoqProject -o Makefile.coq
make -f Makefile.coq
```

`_CoqProject` の論理名前空間は `VTape` です。CI は固定した Rocq イメージで全モジュールのコンパイル、カーネル検査、主要定理の依存公理検査を実行します。ビルド構成は [_CoqProject](_CoqProject)、検査手順は [.github/workflows/rocq-proof-check.yml](.github/workflows/rocq-proof-check.yml) を参照してください。

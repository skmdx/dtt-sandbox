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
| 型保存 | 型付き代入、型妥当性、真の縮約・並列簡約とその閉包。弱化・文脈変換・埋込・代入・シール整合割当の共通型判断移送 |
| 割当の可視性 | グレード整合的な割当のスコープ保存・同時代入の合成、シール整合割当の型保存、シールに整合的な生成再添字付け（任意の型付き割当の型保存は反例あり） |
| 決定手続き | ステージ側条件、型付き項の変換・累積性、整形式文脈での正規項・正規型の型検査、ステージ宣言のみの文脈整形式性 |
| 証明書検査 | 文脈・引数・型判断の有限導出証明書の検査と半決定可能性 |

一般の生構文に対する型検査の全決定可能性、混合文脈の整形式性の全決定手続き、型付きηを含む `DefEq` の決定可能性は未証明です。決定不能と証明したわけではありません。

## ソースの入口

| ファイル | 内容 |
| --- | --- |
| [AlgebraicScope.v](theories/AlgebraicScope.v), [AlgebraicSyntax.v](theories/AlgebraicSyntax.v), [AlgebraicKernel.v](theories/AlgebraicKernel.v) | 独立した構文、スコープ作用、共通走査、判断核 |
| [NativeTypingScope.v](theories/NativeTypingScope.v), [NativeBoundary.v](theories/NativeBoundary.v) | スコープ保存、経路の由来、境界編集 |
| [NativeMembership.v](theories/NativeMembership.v), [NativeComprehension.v](theories/NativeComprehension.v) | グレード付き宣言・所属・文脈内包、参照割当 |
| [NativeAssignmentFusion.v](theories/NativeAssignmentFusion.v), [NativeRawAssignmentFusion.v](theories/NativeRawAssignmentFusion.v) | グレード整合性、割当合成、引き上げ・切断・両軸カットオフの代入代数 |
| [NativeTypedAssignment.v](theories/NativeTypedAssignment.v), [NativeAssignmentBinder.v](theories/NativeAssignmentBinder.v) | 型付き割当、シール整合条件、宣言支持、束縛拡張、割当のβ交換・簡約保存・一般型保存 |
| [NativeMembershipTransport.v](theories/NativeMembershipTransport.v), [NativeTypingTransport.v](theories/NativeTypingTransport.v) | 型付き射影・切断の再添字付け、共通型判断輸送 |
| [NativeParallelDevelopment.v](theories/NativeParallelDevelopment.v), [NativeStrictReduction.v](theories/NativeStrictReduction.v), [NativeFrameAlgebra.v](theories/NativeFrameAlgebra.v) | 代入と並列簡約、完全展開・合流性、真正縮約と型付きフレーム |
| [NativeSNFundamental.v](theories/NativeSNFundamental.v), [NativeSNFull.v](theories/NativeSNFull.v) | 強正規化の意味論と任意文脈の終了性 |
| [NativeCanonicityFull.v](theories/NativeCanonicityFull.v), [NativeSubjectReduction.v](theories/NativeSubjectReduction.v) | canonicity、無矛盾性、型妥当性・型保存 |
| [SurfaceDTT.v](theories/SurfaceDTT.v), [SurfaceElaboration.v](theories/SurfaceElaboration.v), [SurfaceStrongFundamental.v](theories/SurfaceStrongFundamental.v) | 通常の λΠ 計算とネイティブ体系への証明移送 |
| [NativeDifferenceLogic.v](theories/NativeDifferenceLogic.v), [NativeStageDecision.v](theories/NativeStageDecision.v), [NativeFormationDecision.v](theories/NativeFormationDecision.v) | 差分論理、ステージ判定、正規形の型検査 |
| [NativeTypingCertificates.v](theories/NativeTypingCertificates.v) | 導出証明書と網羅列挙 |

旧数値内部表現を撤廃した。実際の演算・判断とすべてのメタ理論はネイティブ構文で検査する。

## ビルド

Rocq 9.1.1 と標準ライブラリが利用できる環境で、リポジトリのルートから:

```sh
rocq makefile -f _CoqProject -o Makefile.coq
make -f Makefile.coq
```

`_CoqProject` の論理名前空間は `VTape` です。CI は固定した Rocq イメージで全モジュールのコンパイル、カーネル検査、主要定理の依存公理検査を実行します。ビルド構成は [_CoqProject](_CoqProject)、検査手順は [.github/workflows/rocq-proof-check.yml](.github/workflows/rocq-proof-check.yml) を参照してください。

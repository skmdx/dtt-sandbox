# gemini-sandbox: Unified Arithmetic Cell-Tape Type Theory ($\mathbf{V}^{\mathrm{Tape}}_{\mathrm{LN},\Box}$)

`skmdx/v-ln-dtt`（直交2軸区間束縛様相依存型理論 $\mathbf{V}^\Pi_{\mathrm{LN},\Box} + \mathcal{M}_{\mathbb{D} \times \mathbb{N}}$）および旧 `tape_syntax.md` を体系全体から見直し、構文・スコープ代数から型判断・定義的等式に至るまですべてを**部品数を削ぎ落とした対称的なセル代数**へと再統合した新仕様 **$\mathbf{V}^{\mathrm{Tape}}_{\mathrm{LN},\Box} + \mathcal{M}_{(\mathbb{D}_{\mathrm{stg}} \times \mathbb{N}_{\mathrm{stg}}) \times (\mathbb{D}_{\mathrm{tm}} \times \mathbb{N}_{\mathrm{tm}})}$** の仕様書・検算ノート・Rocq 機械検証開発リポジトリです。

## 独立した代数的カーネル（非パッキング）

`AlgebraicScope.v`、`AlgebraicSyntax.v`、`AlgebraicKernel.v` が新しい正本です。三種類のセル形状、順序イデアル、アフィン作用、直和の座標、共通層の文脈、局所・自由代入、並列簡約、型判断・定義的等式を数値セルへの変換なしで直接定義しています。`AlgebraicRegression.v` も参照核をインポートせず、Issue #1 の型付けと二つの簡約経路を独立証明します。

旧数値核と移送式の核は検証専用に保持します。表現の同型、スコープ・引き上げ・逆引き上げ・局所/自由代入・並列簡約・変換の同値性、ネイティブ合流性、および型判断・型付き等式の旧判断への健全性を証明しています。一般の旧型判断から新型判断への完全性や `op_step` の任意入力での成功は未主張です。詳細は [独立カーネル設計](notes/07_native_kernel.md)。

## 通常の de Bruijn 依存型理論からの elaboration

`SurfaceDTT.v` は通常の明示型付き λ・Π・適用・有限 Russell 宇宙・0始まり de Bruijn 変数を独立定義します。`SurfaceElaboration.v` の `elaborate` はテープに直接変換し、`elaborate_program` は文脈と項のスコープを検査、`quote` は普通の構文部分を逆変換します。引き上げ・代入・β並列簡約・累積型付け・型付きη等式の保存を証明しています。旧数値実装は参照しません。実行例と範囲は [surface elaboration](notes/08_surface_elaboration.md) を参照してください。

## Canonicity の機械検証

通常の de Bruijn 依存型理論について、階層化された reducibility
candidates と fundamental lemma から、追加の公理なしに閉じた項の
**弱頭 canonicity**、宇宙型・Π型ごとの標準形、および `TypeAt 0`
の非可住性を証明しました。Elaboration の簡約反映も証明し、
同じ到達性を elaboration 後のネイティブテープに移送しました。

**ステージ／シールを含むネイティブ体系全体でも弱頭 canonicity を証明しました。**
ω² の候補階層、両軸の代入交換・弱化、ステージ評価、意味環境の射影と
拡張から、全11推論規則の fundamental lemma を導出し、その前提の
環境法則・閉包法則をすべて公理なしで解消しています。

`NativeCanonicityFull.v` の無条件定理は以下です。

- `native_canonicity`: 空文脈の任意の型付き項は `Steps` で
  弱頭正規形（リテラル宇宙、項/ステージΠ、項/ステージλ）へ到達。
- `native_universe_canonicity` / `native_function_canonicity`:
  宇宙型なら宇宙またはΠ、Π型なら同じ軸のλへ到達。
- `native_type0_consistency`: 最下位宇宙には閉じた型付き項が存在しない。
- `native_universe_rank_canonicity`: 宇宙型から到達するリテラル宇宙の
  序数ランクは元の型のランクより厳密に小さい。

ここでの canonicity は論理的な並列簡約の推移閉包 `Steps` による
**存在的な弱頭到達性**であり、強正規化や決定的評価戦略の終了性、
一般の subject reduction は別の定理です。
証明構造と正確な範囲は [Canonicity の検証ノート](notes/09_canonicity.md) を参照してください。

## 強正規化と無矛盾性

反射的な並列簡約と区別して、真の一縮約 `Contract1` を定義した。
β縮約・シール消去・任意の副枝と継続の縮約を含む。`ContractSN` は
この関係の accessibility であり、構文上同一の結果となる真正縮約も
除外しない。

**通常の依存型理論・ネイティブ体系の双方について、任意の整形式文脈での
型付き項が強正規化することを、追加公理なしで証明した。**
ネイティブの `native_strong_normalization C M T : HasType C M T -> ContractSN M`
は自由/局所の項変数・自由/局所のステージ変数・シールをすべて含む。
自由ステージの評価により型付けを保存し、真正縮約の保存から元の項の
強正規化性を反映する。 `native_no_infinite_reduction`、非反射的な並列
簡約のSN、決定的な全評価器の終了性、全正規形の存在・一意性も証明した。

論理的無矛盾性は `NativeConsistency.v` で、体系内部の
`Π(A : U₁). A` が整形式な型でありながら閉じた項を持たないこととして
証明した。詳細は [強正規化・無矛盾性の検証](notes/10_sn_consistency.md)。

## 型保存と決定手続き

`NativeSubjectReduction.v` で自由・局所の両束縛軸を含む一般の文脈に対し、
型付き代入、型妥当性、真の縮約・並列簡約それぞれの subject reduction を
追加公理なしで証明した。カーネル定義は変更していない。

ステージの全側条件、型付き項の変換・累積性、有限型付け証明書の検査と
半決定可能性、および任意の正規項・正規型の組について、整形式文脈における
型検査の決定手続きを実装した（期待型の整形式性も判定する）。
一般の生構文に対する型検査の全決定可能性は未証明である。
主型の非存在と記号的ランク推論の基礎も形式化した。
詳細は [型保存と決定手続き](notes/11_subject_reduction_and_decision.md)。

## ファイル構成

| パス | 内容 |
| --- | --- |
| [docs/unified_tape_syntax.md](docs/unified_tape_syntax.md) | **［正本］** セル駆動の極小判断核（`WfCtx` 3規則・`Check` 2規則・`HasType` 6規則・`DefEq` 5規則）および合流性メタ理論を含む再統合仕様書 |
| [_CoqProject](_CoqProject) | Rocq / Coq プロジェクト構成（`-Q theories VTape`） |
| [theories/CoreSpec.v](theories/CoreSpec.v) | `Admitted` ゼロの Rocq コア定義（4フィールド `Coord`・5基底 `Cell`・`H_scoped`・修正済み `lift`/`unlift`/`sub_at`/`sub`・2規則 `pstep`/`compl`/`op_step`・極小判断核 `WfCtx`/`HasType`/`DefEq`・混成テレスコープ `WfSpine`） |
| [theories/ScopeSub.v](theories/ScopeSub.v) | `Admitted` ゼロのスコープ保存・引き上げ・代入代数証明（`H_coord`/`H_cell` 完全分類、`H_scoped` 単調性と `lift`/`sub` 保存、`lift`-`sub` 4象限分配則、`sub`-`sub` 4軸対交換定理） |
| [theories/Confluence.v](theories/Confluence.v) | `Admitted` ゼロの並列簡約合流性・単射性証明（`pstep_H_scoped`、`pstep_lift`、`pstep_sub_4`/`2`、Tait–Martin-Löf 三角定理 `pstep_compl`、Church–Rosser `msteps_confluence`、`conv_trans`、宇宙非同値 `~ Conv U_0 U_1`、$\Pi$ 単射性） |
| [theories/Issue1Regression.v](theories/Issue1Regression.v) | [Issue #1](https://github.com/skmdx/gemini-sandbox/issues/1) の旧バグ反例（2経路分岐と非合流性）の形式再現、修正後の `S : U_1` 型付けと両経路 `U_0` 収束証明、および軸2・軸4・混合スパイン・全5種 Birkhoff シールの回帰テスト |
| [theories/KernelEquivalence.v](theories/KernelEquivalence.v) | 旧21規則と新16規則の判断、旧4規則と新2規則の並列簡約、累積・変換・スパインの双方向同値性（旧核は検証用の独立モジュール） |
| [notes/05_kernel_minimization.md](notes/05_kernel_minimization.md) | 判断核の再圧縮と同値性証明の設計・検証方法 |
| [theories/AlgebraicScope.v](theories/AlgebraicScope.v) | 一般の軸集合上のアフィン作用、菱形順序の真のイデアル、セル形状 |
| [theories/AlgebraicSyntax.v](theories/AlgebraicSyntax.v) | セル形状と副枝、局所無名参照、代数的座標 |
| [theories/AlgebraicEncoding.v](theories/AlgebraicEncoding.v) | 検証専用の数値表現との変換 |
| [theories/AlgebraicEquivalence.v](theories/AlgebraicEquivalence.v) | 数値構文との往復同値性、不正な生構文を拒否するインポート |
| [theories/AlgebraicKernel.v](theories/AlgebraicKernel.v) | 独立したスコープ・代入・簡約・型判断・定義的等式の実装（旧核をインポートしない） |
| [theories/AlgebraicRegression.v](theories/AlgebraicRegression.v) | 新構文上の Issue #1、β簡約、シール、負のインポート検査 |
| [theories/AlgebraicBridge.v](theories/AlgebraicBridge.v) | 以前の移送方式の参照専用実装 |
| [theories/AlgebraicBridgeRegression.v](theories/AlgebraicBridgeRegression.v) | 旧移送方式の回帰検査 |
| [theories/NativeOperationsEquivalence.v](theories/NativeOperationsEquivalence.v) | 独立演算との同値性・成功結果の対応 |
| [theories/NativeKernelEquivalence.v](theories/NativeKernelEquivalence.v) | 独立簡約・変換の同値性と合流性、ステージ意味論・型判断の健全性 |
| [theories/SurfaceDTT.v](theories/SurfaceDTT.v) | 独立した通常の依存型理論のソース構文・β変換・型判断・型付きη |
| [theories/SurfaceElaboration.v](theories/SurfaceElaboration.v) | テープへの実行可能なelaboration、逆変換、型付けと等式の保存 |
| [theories/SurfaceRegression.v](theories/SurfaceRegression.v) | 多相恒等関数の依存型付け・具体化・β簡約・η・スコープ検査 |
| [notes/08_surface_elaboration.md](notes/08_surface_elaboration.md) | 通常の依存型理論からの変換設計と利用例 |
| [notes/07_native_kernel.md](notes/07_native_kernel.md) | 独立核への移行と検証範囲 |
| [notes/06_algebraic_kernel.md](notes/06_algebraic_kernel.md) | 代数的表現の設計・証明と検証範囲 |
| [notes/01_audit_and_redesign.md](notes/01_audit_and_redesign.md) | 旧 `tape_syntax.md` における7つの構造的欠陥の根本原因分析と4つの再統合設計原理 |
| [notes/02_algebraic_verification.md](notes/02_algebraic_verification.md) | $\mathcal{H}_{\mathrm{coord}} = 0$・$\mathcal{H}_{\mathrm{cell}} = 0$ の完全分類、Birkhoff 5モードシール束のバリア不変性、2次元引き上げ交換律と $\omega^2$ 共通上界補題の検算ノート |
| [notes/03_judgment_collapse.md](notes/03_judgment_collapse.md) | 判断層の規則爆発（36コンストラクタ）の原因分析、Geuvers 累積反例監査、および `step_ctx` / `dual_elim` による極小核への圧縮ノート |
| [notes/04_issue1_fix_and_confluence.md](notes/04_issue1_fix_and_confluence.md) | Issue #1（`lift` カットオフ更新漏れ）の修正監査と `ScopeSub.v` / `Confluence.v` / `Issue1Regression.v` の証明構成ノート |

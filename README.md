# gemini-sandbox: Unified Arithmetic Cell-Tape Type Theory ($\mathbf{V}^{\mathrm{Tape}}_{\mathrm{LN},\Box}$)

`skmdx/v-ln-dtt`（直交2軸区間束縛様相依存型理論 $\mathbf{V}^\Pi_{\mathrm{LN},\Box} + \mathcal{M}_{\mathbb{D} \times \mathbb{N}}$）および旧 `tape_syntax.md` を体系全体から見直し、構文・スコープ代数から型判断・定義的等式に至るまですべてを**部品数を削ぎ落とした対称的なセル代数**へと再統合した新仕様 **$\mathbf{V}^{\mathrm{Tape}}_{\mathrm{LN},\Box} + \mathcal{M}_{(\mathbb{D}_{\mathrm{stg}} \times \mathbb{N}_{\mathrm{stg}}) \times (\mathbb{D}_{\mathrm{tm}} \times \mathbb{N}_{\mathrm{tm}})}$** の仕様書・検算ノート・Rocq 機械検証開発リポジトリです。

## 代数的な表現（非パッキング）

`AlgebraicScope.v`、`AlgebraicSyntax.v`、`AlgebraicKernel.v` は、順序イデアル・正負セル・直和で構成した座標・2層文脈による新しい入口です。整数コードや8フィールドの同時比較を要求しません。整形式の数値構文との逆写像を `AlgebraicEquivalence.v` で証明し、ネイティブなスコープ検査・引き上げ・並列簡約を旧体系と照合しています。型判断と一部の代入・演算は検証済みの算術カーネルへの厳密な移送を使用します。詳細は [代数的セル設計](notes/06_algebraic_kernel.md) を参照してください。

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
| [theories/AlgebraicEquivalence.v](theories/AlgebraicEquivalence.v) | 数値構文との往復同値性、不正な生構文を拒否するインポート |
| [theories/AlgebraicKernel.v](theories/AlgebraicKernel.v) | スコープ・引き上げ・並列簡約の直接実装、文脈操作と型付けインターフェース、合流性 |
| [theories/AlgebraicRegression.v](theories/AlgebraicRegression.v) | 新構文上の Issue #1、β簡約、シール、負のインポート検査 |
| [notes/06_algebraic_kernel.md](notes/06_algebraic_kernel.md) | 代数的表現の設計・証明と検証範囲 |
| [notes/01_audit_and_redesign.md](notes/01_audit_and_redesign.md) | 旧 `tape_syntax.md` における7つの構造的欠陥の根本原因分析と4つの再統合設計原理 |
| [notes/02_algebraic_verification.md](notes/02_algebraic_verification.md) | $\mathcal{H}_{\mathrm{coord}} = 0$・$\mathcal{H}_{\mathrm{cell}} = 0$ の完全分類、Birkhoff 5モードシール束のバリア不変性、2次元引き上げ交換律と $\omega^2$ 共通上界補題の検算ノート |
| [notes/03_judgment_collapse.md](notes/03_judgment_collapse.md) | 判断層の規則爆発（36コンストラクタ）の原因分析、Geuvers 累積反例監査、および `step_ctx` / `dual_elim` による極小核への圧縮ノート |
| [notes/04_issue1_fix_and_confluence.md](notes/04_issue1_fix_and_confluence.md) | Issue #1（`lift` カットオフ更新漏れ）の修正監査と `ScopeSub.v` / `Confluence.v` / `Issue1Regression.v` の証明構成ノート |

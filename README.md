# gemini-sandbox: Unified Arithmetic Cell-Tape Type Theory ($\mathbf{V}^{\mathrm{Tape}}_{\mathrm{LN},\Box}$)

`skmdx/v-ln-dtt`（直交2軸区間束縛様相依存型理論 $\mathbf{V}^\Pi_{\mathrm{LN},\Box} + \mathcal{M}_{\mathbb{D} \times \mathbb{N}}$）および旧 `tape_syntax.md` を体系全体から見直し、構文・スコープ代数から型判断・定義的等式に至るまですべてを**部品数を削ぎ落とした対称的なセル代数**へと再統合した新仕様 **$\mathbf{V}^{\mathrm{Tape}}_{\mathrm{LN},\Box} + \mathcal{M}_{(\mathbb{D}_{\mathrm{stg}} \times \mathbb{N}_{\mathrm{stg}}) \times (\mathbb{D}_{\mathrm{tm}} \times \mathbb{N}_{\mathrm{tm}})}$** の仕様書・検算ノート・Rocq リファレンス定義リポジトリです。

## ファイル構成

| パス | 内容 |
| --- | --- |
| [docs/unified_tape_syntax.md](docs/unified_tape_syntax.md) | **［正本］** セル駆動の極小判断核（`WfCtx` 4規則・`HasType` 6規則・`DefEq` 7規則）を含む再統合仕様書 |
| [theories/CoreSpec.v](theories/CoreSpec.v) | `Admitted` ゼロの Rocq コア定義（4フィールド `Coord`・5基底 `Cell`・`H_scoped`・単一 `sub`・4規則 `pstep`・極小判断核 `WfCtx`/`HasType`/`DefEq`・混成テレスコープ `WfSpine` と旧個別規則の導出証明） |
| [notes/01_audit_and_redesign.md](notes/01_audit_and_redesign.md) | 旧 `tape_syntax.md` における7つの構造的欠陥（異軸代入の変数捕獲バグを含む）の根本原因分析と4つの再統合設計原理 |
| [notes/02_algebraic_verification.md](notes/02_algebraic_verification.md) | $\mathcal{H}_{\mathrm{coord}} = 0$・$\mathcal{H}_{\mathrm{cell}} = 0$ の完全分類証明、Birkhoff 5モードシール束のバリア突破ゼロ証明、2次元引き上げ交換律と $\omega^2$ 共通上界補題の検算ノート |
| [notes/03_judgment_collapse.md](notes/03_judgment_collapse.md) | 判断層の規則爆発（36コンストラクタ）の原因分析、Geuvers 累積反例と右辺型付け監査、および `step_ctx` / `dual_elim` による極小核への圧縮ノート |

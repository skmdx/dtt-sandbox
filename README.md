# gemini-sandbox: Unified Arithmetic Cell-Tape Type Theory ($\mathbf{V}^{\mathrm{Tape}}_{\mathrm{LN},\Box}$)

`skmdx/v-ln-dtt`（直交2軸区間束縛様相依存型理論 $\mathbf{V}^\Pi_{\mathrm{LN},\Box} + \mathcal{M}_{\mathbb{D} \times \mathbb{N}}$）および旧 `tape_syntax.md` を体系全体から見直し、対症療法的なパッチを追加するのではなく**部品数を削ぎ落とした対称的な代数構造**へと再統合した新仕様 **$\mathbf{V}^{\mathrm{Tape}}_{\mathrm{LN},\Box} + \mathcal{M}_{(\mathbb{D}_{\mathrm{stg}} \times \mathbb{N}_{\mathrm{stg}}) \times (\mathbb{D}_{\mathrm{tm}} \times \mathbb{N}_{\mathrm{tm}})}$** の仕様書・検算ノート・Rocq リファレンス定義リポジトリです。

## ファイル構成

| パス | 内容 |
| --- | --- |
| [docs/unified_tape_syntax.md](docs/unified_tape_syntax.md) | **［正本］** 再統合された無タグ算術セル・テープ依存型理論 $\mathbf{V}^{\mathrm{Tape}}_{\mathrm{LN},\Box} + \mathcal{M}_{(\mathbb{D} \times \mathbb{N})^2}$ の完全仕様書 |
| [theories/CoreSpec.v](theories/CoreSpec.v) | 4フィールド `Coord`・5基底 `Cell`・`monus` ハミルトニアン `H_scoped`・2次元引き上げ単一 `sub`・4規則 `pstep`/`compl`/`op_step`・`WfStageCtx`/`HasType`/`DefEq`・多相テンプレート例を収録した Rocq コア定義 |
| [notes/01_audit_and_redesign.md](notes/01_audit_and_redesign.md) | 旧 `tape_syntax.md` における7つの構造的欠陥（異軸代入の変数捕獲バグを含む）の根本原因分析と4つの再統合設計原理 |
| [notes/02_algebraic_verification.md](notes/02_algebraic_verification.md) | $\mathcal{H}_{\mathrm{coord}} = 0$・$\mathcal{H}_{\mathrm{cell}} = 0$ の完全分類証明、Birkhoff 5モードシール束のバリア突破ゼロ証明、2次元引き上げ交換律と $\omega^2$ 共通上界補題の検算ノート |

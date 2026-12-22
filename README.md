# gemini-sandbox: Unified Arithmetic Cell-Tape Type Theory ($\mathbf{V}^{\mathrm{Tape}}_{\mathrm{LN},\Box}$)

`skmdx/v-ln-dtt` および `tape_syntax.md` の構文・型体系・様相意味論を再統合し、発見された6つの構造的欠陥（Type Validity 崩壊・Canonicity 崩壊・シール代入バリア突破・ハミルトニアン多項式バグ・自由軸ソート衝突・異軸局所ステージ変数捕獲と並列簡約連鎖）をパッチではなく単一の代数的対称性によって根本から解消した再設計仕様と Rocq コア定義を格納するリポジトリ。

## ドキュメント・ファイル構成（作業進行中）

- `notes/01_audit_and_redesign.md` — 旧 `tape_syntax.md` の6つの構造的穴の反例分析と、4つの統合設計原理による再設計ブループリント
- `notes/02_algebraic_verification.md` — ハミルトニアン $\mathcal{H} = 0$ の完全分類証明・シール束の代入不変性証明・異軸双極子の合流性検算ノート（作成予定）
- `theories/CoreSpec.v` — 再統合体系 $\mathbf{V}^{\mathrm{Tape}}_{\mathrm{LN},\Box}$ の Rocq コア定義リファレンス（作成予定）
- `docs/unified_tape_syntax.md` — 再統合された無タグ算術セル・テープ依存型理論 $\mathbf{V}^{\mathrm{Tape}}_{\mathrm{LN},\Box} + \mathcal{M}_{(\mathbb{D} \times \mathbb{N})^2}$ の完全仕様書（作成予定）

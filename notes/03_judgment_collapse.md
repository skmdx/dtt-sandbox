# 03. 判断規則の爆発の原因分析とセル代数による最小核への圧縮ノート

本ノートでは、`theories/CoreSpec.v`（第1版）において構文・スコープ代数は無タグの数値セル・テープに統一されていたにもかかわらず、判断層（`WfStageCtx` 4規則 ＋ `WfCtx` 7規則 ＋ `HasType` 11規則 ＋ `DefEq` 14規則 ＝ **計36コンストラクタ**）が手書きで爆発していた原因を分析し、メタ理論（合流性・Type Validity・主語簡約・意味論的健全性・Rocq の `Combined Scheme` 自動生成）を一切損なわずに**計21個の極小コンストラクタ（`HasType` 6規則・`WfCtx` 4規則・`DefEq` 7規則＋2行補助2対）**へ圧縮する設計を検証する。

---

## 1. なぜ判断層だけが36規則に爆発していたのか（4つの原因と1つの潜在バグ）

1. **仮想コンストラクタへの再展開**：
   構文層では `Cell` の電荷 $(d_s, d_t)$ とロール $r \in \{1, 2\}$ によってステージと項・$\lambda$ と $\Pi$・関数適用とステージ具体化を単一構造に統合していたのに、`HasType` と `DefEq` では `(stg / tm) × (lam / pi / elim)` をすべて個別規則へ手書き展開していた。
2. **8引数の生環境展開と `WfStageCtx`・`parse_stage_*` の重複**：
   全規則が `Gs Sg Gt Dl is_b m it_b n` の8引数を毎回受け取り、さらに `cell_stage` の `list tm` と `StageDecl` の `Coord` の間を変換する `parse_stage_tm` / `parse_stage_list` が全ステージ規則を肥大化させていた。また `WfStageCtx`（4規則）の性質（妥当評価の存在 `exists F B, ValidStageVal`）は `WfCtx` 上の6行の帰納法で直接得られるため独立帰納型として不要であった（`Cumul` の推移律や単射性は `WfStageCtx` にすら依存しない）。
3. **なぜ `Conv` に型なし $(\eta)$ を入れて `DefEq` を非帰納的定義に潰せないか（Geuvers 反例と強累積性）**：
   強累積宇宙 $\mathcal{U}_0 \preceq \mathcal{U}_1$ を持つ体系では、$t := \lambda(x : \mathcal{U}_0).\,\big((\lambda(y : \mathcal{U}_1).\, y)\ x\big) : \mathcal{U}_0 \to \mathcal{U}_1$ が整形式に型付けされる。もし型検査なしの `Conv` に型なし $(\eta)$ 簡約を入れると、
   - 内側 $(\beta)$ 簡約：$t \to_\beta \lambda(x : \mathcal{U}_0).\, x$
   - 外側型なし $(\eta)$ 簡約：$t \to_\eta \lambda(y : \mathcal{U}_1).\, y$
   となり、$\mathcal{U}_0 \not\simeq \mathcal{U}_1$ のため正規形が一意に合流しなくなる（Geuvers 1992 の累積宇宙版）。したがって `skmdx/v-ln-dtt` と同様、**`Conv` は純粋な $(\beta)$＋シール展開（Tait–Martin-Löf 合流性と $\Pi$ 単射性を保証）に留め、$(\eta)$ は型付き判断 `DefEq` 側に置く設計自体は本質的**である。
4. **［監査で発見された第1版 `CoreSpec.v` の潜在バグ］**：
   第1版 `CoreSpec.v` の `eq_decl_lam` と `eq_decl_pi` は、ドメインが $(\eta)$ 等式 $A \equiv_{\beta\eta} A'$ で変化した際の右辺全体の型付け前提 `HasType C (decl_1 A' |> M') (decl_2 A |> B)` を欠いていた（オリジナル `v-ln-dtt/theories/Typing.v` の `eq_bind`・`eq_prod` には明示されていた前提）。`Cumul` は `Conv` のみを見るため、$A$ と $A'$ が $(\eta)$ で異なる場合には右辺の型保存 `defeq_typed` にこの両端型付け前提が不可欠となる。そして**両端型付けを前提に置くと、実は7本のセル合同規則がたった2本の直交規則に完全統合できる**。

---

## 2. セル代数による判断層の5つの統合メカニズム

### 2.1 単一環境レコード `Ctx`・多相 `lookup`・`stage_cell` による変換述語の消去

1. 8引数の環境状態を単一レコード `Ctx := mkCtx { ctx_Gs; ctx_is; ctx_Sg; ctx_m; ctx_Gt; ctx_it; ctx_Dl; ctx_n }` に束ね、4種の変数参照を2つの型多相関数 `lookup_free {V}` と `lookup_local {V} lift1` に統一する。
2. ステージ区間宣言 `d : StageDecl` から直接セルを構成する標準埋め込み
   $$\mathrm{stage\_cell}(r, d) \;:=\; \mathsf{cell\_stage}\big(r,\; \mathrm{sd\_lim}(d),\; \mathrm{tm\_stage}(\mathrm{sd\_up}(d)),\; \mathrm{map}\ \mathrm{tm\_stage}\ (\mathrm{sd\_lows}(d))\big)$$
   と逆射影 `cell_to_sdecl` を導入する。`StageDeclWf`（$\sigma = 1 \implies \mathrm{co\_sort} = 0$）のもとで `cell_to_sdecl (stage_cell r d) = d` が恒等的に成り立つため、`parse_stage_tm` と `parse_stage_list` は完全に消滅する。

### 2.2 `HeadType` による全原子葉規則の単一化（3規則 $\to$ 1規則 `h_head`）

0セル葉 `Node [] hd`（$\mathcal{H}_{\mathrm{coord}}(\mathit{hd}) = 0$）の型付けは、ソートと軸 `(co_sort hd, co_axis hd)` による非再帰的定義 `HeadType C hd T` によって単一規則 `h_head` に統合される：
- `(1, _)`（宇宙ヘッド $\mathcal{U}(s_1)$）：$\exists s_2,\ \mathrm{StageLt}(C, s_1, s_2) \land T = \mathcal{U}(s_2)$
- `(2, 3)`（自由項変数 $\mathsf{fv}_{\mathrm{tm}}(x)$）：$x < i_t \land \mathrm{lookup\_free}(\Gamma_{\mathrm{tm}}, x) = \mathrm{Some}\ T$
- `(2, 4)`（局所項変数 $\mathsf{bv}_{\mathrm{tm}}(y)$）：$\mathrm{lookup\_local}(\mathrm{lift}_4\ 1\ 0, \Delta, y) = \mathrm{Some}\ T$

### 2.3 正負双極子演算 `with_role`・`dual_elim` による `WfCtx`（4規則）と `HasType`（6規則）の圧縮

正電荷セル $c$（$Q = +1$、標準形として $r = 2$ に正規化した `stage_cell 2 d` または `cell_decl 2 A`）の妥当性を表す2規則述語 `WfDom C c s_dom` と、その双対負セルへの実引数適合を表す2規則述語 `WfArg C P c` を置く：

- **`WfDom`**（2規則：`dom_stg`, `dom_tm`）：
  `WfCtx` の自由拡張 `ctx_free`（$m=n=0$）・局所拡張 `ctx_local`・抽象導入 `h_lam`・依存積形成 `h_pi` の**4箇所すべてで同じ `WfDom` を共有**する。
- **`h_lam`（全 $\lambda/\Lambda$ 統合）**：
  `WfDom C c s_dom` のもとで `push_local c C` 上に $B : \mathcal{U}(s_{\mathrm{cod}})$ と $M : B$ があれば、`with_role 1 c |> M : c |> B`。
- **`h_pi`（全 $\Pi$ 統合）**：
  `WfDom C c s_dom` かつ `StageLe C s_dom s` のもとで、`push_local c C` 上に $B : \mathrm{lift}_2(\mathrm{pos}(d_s(c)), 0, \mathcal{U}(s))$ があれば、`c |> B : \mathcal{U}(s)`。
  （$d_s = 0$ の項 $\Pi$ では `lift 2 0 0 (U s) = U s`、$d_s = 1$ のステージ多相 $\Pi$ では `lift 2 1 0 (U s) = U (s^{\uparrow_2 1}_0)` に自動簡約される。）
- **`h_elim`（全除去・双極子生成統合）**：
  双対負セル構成子 $\mathrm{dual\_elim}(c, P) := \mathrm{mkCell}(1, 1,1,1,1, -d_s(c), -d_t(c), 0, [P])$ を用いると、`dual_elim (cell_decl 2 A) P = cell_earg P` かつ `dual_elim (stage_cell 2 d) s = cell_estage s` が定義上一致する。よって $M : (c \triangleright B)$ かつ `WfArg C P c` から直ちに
  $$\mathrm{dual\_elim}(c, P) \triangleright M \;:\; \mathrm{sub}(\mathrm{pos\_axis}(c),\; P,\; 0,\; B)$$
  が単一規則で導かれる。

*(※ Rocq 実装上の重要ポイント：`DomOf` 等を `Definition` 内の `match` と `/\` で書いて `HasType` を埋め込むと、Rocq カーネルの厳密正値性検査は通るものの自動生成される `HasType_ind` が `match` 内部の誘導仮定を生成しない。2コンストラクタの相互帰納述語 `with WfDom ... with WfArg ...` とすることで、カスタム帰納原理を1行も書かずに `Combined Scheme` から完全な相互帰納原理が自動生成される。)*

### 2.4 ハミルトニアン遷移の圏論的持ち上げ `step_ctx` と `DefEq` の圧縮（14規則 $\to$ 7規則）

全木ハミルトニアン $\mathcal{H}_{\mathrm{scoped}}$ のスコープ更新 $(k_1 l_1,\ k_2 m + \mathrm{pos}(d_s),\ k_3 l_3,\ k_4 n + \mathrm{pos}(d_t))$ をそのまま文脈 `Ctx` へ持ち上げた単一遷移関数

$$\mathrm{step\_ctx}(c, C) \;:=\; \mathrm{push\_local}\big(c,\; \mathrm{project\_ctx}(c, C)\big)$$

を定義する（ただし非シール `is_seal_b c = false` では `project_ctx c C := C` とすることで抽象変数 `C` 上でも `cbn` 簡約が素通しになる）。

5種すべての基底セルにおいて、`c |> M` の継続テープ `M` が型付けされる文脈は例外なく `step_ctx c C` に一致する：
- `stage_cell r d` $\mapsto$ `(Gs, d :: Sg, Gt, map (lift 2 1 0) Dl)`
- `cell_decl r A` $\mapsto$ `(Gs, Sg, Gt, A :: Dl)`
- `cell_estage s` / `cell_earg P` $\mapsto$ `C`
- `cell_seal k1 k2 k3 k4` $\mapsto$ `project_ctx c C`

これにより、`DefEq` の全14規則は以下の**7規則のみ**（しかもすべて非ネストのフラットなコンストラクタであり、Rocq 標準の `DefEq_ind` がそのまま生成され、`defeq_typed` が1行で証明完了する）へと潰れる：

1. **`eq_conv`**：`HasType C M T -> HasType C N T -> Conv M N -> DefEq C M N T`（`eq_refl` と `eq_pstep` と多段階 $\beta$/シール変換を一括統合）
2. **`eq_sym`** / 3. **`eq_trans`** / 4. **`eq_cumul`**：対称・推移・強累積型変換
5. **`eq_eta`（両軸統合 $\eta$）**：`c_role c = 2` の正セルに対し、単一展開式
   $$\eta_{\mathrm{expand}}(c, M) \;:=\; \mathrm{with\_role}(1, c) \triangleright \mathrm{dual\_elim}\big(c, \mathrm{var0\_for}(c)\big) \triangleright \mathrm{lift}(\mathrm{pos\_axis}(c), 1, 0, M)$$
   （ここで $\mathrm{var0\_for}(c) := \mathrm{Node}([], \mathrm{mkCoord}(2 \cdot \mathrm{pos}(d_t(c)), \mathrm{pos\_axis}(c), 0, 0))$ は $d_s=1$ で `tm_stage (c_bstg 0 0)`、$d_t=1$ で `tm_btm 0` に自動一致する！）を用いて `DefEq C (eta_expand c M) M (c |> B)` を与える。
6. **`eq_body`（全5セル共通の継続テープ合同規則）**：
   `HasType C (c |> M) T -> HasType C (c |> M') T -> DefEq (step_ctx c C) M M' U -> DefEq C (c |> M) (c |> M') T`
7. **`eq_arg`（副次枝項を持つ全セル `decl_1`, `decl_2`, `earg` 共通の引数合同規則）**：
   `c_ds c = 0 -> c_args c = [a] -> HasType C (c |> M) T -> HasType C (with_args [a'] c |> M) T -> DefEq C a a' U -> DefEq C (c |> M) (with_args [a'] c |> M) T`

---

## 3. 意味論的健全性と旧36規則の完全導出可能性の確認

- **累積 Grothendieck 宇宙モデルにおける健全性**：
  部分集合累積性 $V_\alpha \subseteq V_\beta$ を持つ標準集合論／前層モデルでは、整形式項の解釈 $\llbracket M \rrbracket_\gamma$ は型導出 $T$ に依存しない Curry 型評価で定まる。`eq_body` では任意の $\gamma \in \llbracket C \rrbracket$ に対する継続評価環境が $\llbracket \mathrm{step\_ctx}(c, C) \rrbracket$ に属するため $\llbracket M \rrbracket_{\gamma'} = \llbracket M' \rrbracket_{\gamma'}$ から $\llbracket c \triangleright M \rrbracket_\gamma = \llbracket c \triangleright M' \rrbracket_\gamma \in \llbracket T \rrbracket_\gamma$ が従い、`eq_arg` では $\llbracket a \rrbracket_\gamma = \llbracket a' \rrbracket_\gamma$（同一の定義域集合または同一の実引数要素）から $\llbracket c[a] \triangleright M \rrbracket_\gamma = \llbracket c[a'] \triangleright M \rrbracket_\gamma \in \llbracket T \rrbracket_\gamma$ が直ちに従う。
- **旧規則の2行導出**：
  旧 `eq_decl_lam`, `eq_decl_pi`, `eq_earg` はすべて中間項 `c[a] |> M'`（左辺のドメイン・引数 `a` と右辺の本体 `M'` の組み合わせ；`defeq_typed` により常に元の型 `T` で整形式！）を経由する `eq_trans (eq_body ...) (eq_arg ...)` として2行で導出でき、旧 `eq_stg_lam`, `eq_stg_pi`, `eq_estage`, `eq_seal` はすべて `eq_body` 単体から1行で導出できる。

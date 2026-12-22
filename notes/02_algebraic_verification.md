# 02. 代数的完全分類・シール代入不変性・異軸合流性の検算ノート

本ノートでは、`notes/01_audit_and_redesign.md` で策定した再統合体系 $\mathbf{V}^{\mathrm{Tape}}_{\mathrm{LN},\Box}$ の数理的コア（ハミルトニアン零点分類・5モードシール束のバリア不変性・2次元引き上げ代入の交換律・Tait–Martin-Löf 三角性質・$\omega^2$ 区間順序の共通上界補題）をすべて手計算で検算・証明する。

---

## 1. 座標ハミルトニアン $\mathcal{H}_{\mathrm{coord}}(h) = 0$ の完全分類

4フィールド純数値レコード $h = (s, a, i, \mathit{off}) \in \mathbb{N} \times \mathbb{N} \times \mathbb{Z} \times \mathbb{N}$ に対し、$\mathrm{pos}(z) := \mathrm{Z.to\_nat}(z) = \max(0, z)$ を用いて

$$\begin{aligned}
\mathcal{H}_{\mathrm{coord}}(s, a, i, \mathit{off}) \;:=\;& \big(s(s-1)(s-2)\big)^2 \\
&+ \big(s(s-1)(a-3)(a-4)\big)^2 + \big((s-2)a(a-1)(a-2)\big)^2 \\
&+ \big((a-1)(a-3)\,\mathrm{pos}(-i)\big)^2 + \big(s(s-1)\,\mathit{off}\big)^2
\end{aligned}$$

と定義する。

**定理 1.1（原子座標の完全分類）**：$\mathcal{H}_{\mathrm{coord}}(s, a, i, \mathit{off}) = 0$ の解は以下の8族（3ソート×5軸）に限られる。

1. 第1項 $= 0 \iff s \in \{0, 1, 2\}$。
2. $s \in \{0, 1\}$ のとき：$s(s-1) = 0$ かつ $s - 2 \in \{-2, -1\} \neq 0$ より第3項から $a \in \{0, 1, 2\}$、第5項は恒等的に $0$（任意の $\mathit{off} \in \mathbb{N}$ を許容）。
   - $a = 0$（定数順序数 $\underline{\omega \cdot t + \mathit{off}}$ またはその宇宙 $\mathcal{U}(\underline{\omega \cdot t + \mathit{off}})$）：$(0-1)(0-3) = 3 \neq 0 \implies \mathrm{pos}(-i) = 0 \iff i \ge 0$。
   - $a = 1$（自由ステージ $\mathsf{fv}_{\mathrm{stg}}(x)^{+\mathit{off}}$ またはその宇宙）：$(1-1)(1-3) = 0 \implies i \in \mathbb{Z}$ 任意。
   - $a = 2$（局所ステージ $\mathsf{bv}_{\mathrm{stg}}(j)^{+\mathit{off}}$ またはその宇宙）：$(2-1)(2-3) = -1 \neq 0 \implies \mathrm{pos}(-i) = 0 \iff i \ge 0$。
3. $s = 2$（項・型変数）のとき：$s - 2 = 0$ かつ $s(s-1) = 2 \neq 0$ より第2項から $a \in \{3, 4\}$、第5項から $\mathit{off} = 0$。
   - $a = 3$（自由項パラメータ $\mathsf{fv}_{\mathrm{tm}}(x)$）：$(3-1)(3-3) = 0 \implies i \in \mathbb{Z}$ 任意、$\mathit{off} = 0$。
   - $a = 4$（局所項束縛変数 $\mathsf{bv}_{\mathrm{tm}}(y)$）：$(4-1)(4-3) = 3 \neq 0 \implies \mathrm{pos}(-i) = 0 \iff i \ge 0$、$\mathit{off} = 0$。 $\square$

---

## 2. セル・ハミルトニアン $\mathcal{H}_{\mathrm{cell}}(c) = 0$ の完全分類

セル $c = (r;\; k_1, k_2, k_3, k_4;\; d_s, d_t;\; L;\; \mathit{args})$ に対し、$A := |\mathit{args}|$、$K := k_1 k_2 k_3 k_4$、$S := d_s^2 + d_t^2$、$Q := d_s + d_t$ とおき、

$$\begin{aligned}
\mathcal{H}_{\mathrm{cell}}(c) \;:=\;& \sum_{j=1}^4 \big(k_j(k_j - 1)\big)^2 + \big(L(L - 1)\big)^2 \\
&+ \big(k_2(1 - k_1)\big)^2 + \big(k_3(1 - k_1)\big)^2 + \big(k_4(1 - k_2)\big)^2 + \big(k_4(1 - k_3)\big)^2 \\
&+ (S - K)^2 + \big((r - 1)(r - 2)\big)^2 + \big((1 - Q)(r - 1)\big)^2 + \big(L(d_s - 1)\big)^2 \\
&+ \big((1 - S)A\big)^2 + \big(S(1 \stackrel{.}{-} A)\big)^2 + \big(S(d_s - 1)(A - 1)\big)^2
\end{aligned}$$

と定義する。

**定理 2.1（5基底セルの完全分類）**：$\mathcal{H}_{\mathrm{cell}}(c) = 0$ が成り立つ必要十分条件は、$c$ が以下の5種の基底セルのいずれかに一致することである。

*証明*：
1. 第1行より $k_1, k_2, k_3, k_4, L \in \{0, 1\}$、したがって $K \in \{0, 1\}$。
2. $(S - K)^2 = 0$ より $S = d_s^2 + d_t^2 = K \in \{0, 1\}$。
3. **Case $K = 0$（シール）**：
   - $S = 0 \implies d_s = 0,\ d_t = 0,\ Q = 0$。
   - $(1 - Q)(r - 1) = r - 1 = 0 \implies r = 1$。
   - $L(0 - 1) = -L = 0 \implies L = 0$。
   - $(1 - 0)A = A = 0 \implies |\mathit{args}| = 0$。
   - 第2行（Birkhoff 条件）：もし $k_4 = 1$ なら $k_2 = k_3 = 1 \implies k_1 = 1 \implies K = 1$ で矛盾。よって自動的に $k_4 = 0$。$k_1 = 0$ なら $k_2 = k_3 = 0$ で $(0,0,0,0)$。$k_1 = 1$ なら $(k_2, k_3) \in \{0, 1\}^2$ は任意で $(1,0,0,0), (1,1,0,0), (1,0,1,0), (1,1,1,0)$ の4通り。計5通りの `cell_seal` に厳密一致する。
4. **Case $K = 1$（能動セル）**：
   - $\vec{k} = (1, 1, 1, 1)$ かつ $S = d_s^2 + d_t^2 = 1 \implies (d_s, d_t) \in \{(+1,0), (-1,0), (0,+1), (0,-1)\}$。
   - $S(1 \stackrel{.}{-} A) = 0 \implies A \ge 1$。
   - $(d_s, d_t) = (+1, 0)$（`cell_stage`）：$Q = +1$ より $r \in \{1, 2\}$、$L \in \{0, 1\}$、$A \ge 1$。
   - $(d_s, d_t) = (-1, 0)$（`cell_estage`）：$Q = -1 \implies r = 1$、$L(-2) = 0 \implies L = 0$、$(-2)(A - 1) = 0 \implies A = 1$。
   - $(d_s, d_t) = (0, +1)$（`cell_decl`）：$Q = +1 \implies r \in \{1, 2\}$、$L(-1) = 0 \implies L = 0$、$(-1)(A - 1) = 0 \implies A = 1$。
   - $(d_s, d_t) = (0, -1)$（`cell_earg`）：$Q = -1 \implies r = 1$、$L(-1) = 0 \implies L = 0$、$(-1)(A - 1) = 0 \implies A = 1$。 $\square$

---

## 3. Birkhoff 5モードシール束の `WfCtx` 保存と代入バリア不変性

4層環境 $(\Gamma_{\mathrm{stg}} \mid \Sigma \mid \Gamma_{\mathrm{tm}} \mid \Delta)$ に対するマスク $\vec{k} = (k_1, k_2, k_3, k_4)$ の環境射影を

$$\mathrm{restrict}_{\vec{k}}(\Gamma_{\mathrm{stg}}, i_s;\; \Sigma, m;\; \Gamma_{\mathrm{tm}}, i_t;\; \Delta, n) \;:=\; \big(\Gamma_{\mathrm{stg}}|_{k_1},\; \Sigma|_{k_2},\; \Gamma_{\mathrm{tm}}|_{k_3},\; \Delta|_{k_4}\big)$$

（ただし $k_{\mathrm{ax}} = 1$ ならそのまま保持、$k_{\mathrm{ax}} = 0$ なら空環境・基点 $d_0$ / 長さ $0$ に射影）と定める。

**定理 3.1（無条件の制限環境整形式性）**：
任意の整形式環境 $\vdash (\Gamma_{\mathrm{stg}} \mid \Sigma \mid \Gamma_{\mathrm{tm}} \mid \Delta)\ \mathrm{ctx}$ と $\mathcal{H}_{\mathrm{cell}}(\mathsf{seal}(\vec{k})) = 0$ なる任意のシールマスク $\vec{k}$ に対し、追加仮定なしで $\vdash \mathrm{restrict}_{\vec{k}}(\dots)\ \mathrm{ctx}$ が成り立つ。

*証明*：
- $\Gamma_{\mathrm{stg}}$ の各区間境界 $(L \prec_{\mathit{lim}} U)$ は先行する $\Gamma_{\mathrm{stg}}$ のみを参照する。
- $\Sigma$ の各区間境界 $(L \prec_{\mathit{lim}} U)$ は $\Gamma_{\mathrm{stg}}$ と先行する $\Sigma$ のみを参照するため、$k_2 = 1 \implies k_1 = 1$ のもとで常に閉じる。
- $\Gamma_{\mathrm{tm}}$ の各型 $A_x$ は $(m, n) = (0, 0)$ で導入されるため $\Gamma_{\mathrm{stg}}$ と先行する $\Gamma_{\mathrm{tm}}$ のみを参照し、$\Sigma$ にも $\Delta$ にも依存しない。よって $k_3 = 1 \implies k_1 = 1$ のもとで（$k_2 = 0$ で $\Sigma$ が消去されても！）常に閉じる。
- 任意の真のシールは $k_4 = 0$（$\Delta_0 = \cdot$）を満たす。よって5種すべてで整形式性が保たれる。 $\square$

**定理 3.2（4軸すべての代入におけるバリア突破ゼロ定理）**：
1. `sub 4 P c`（局所項代入）：すべてのシールが $k_4 = 0$ を持つため、**全5モードを $O(1)$ でスキップ**し、シール内部へ一切進入しない。
2. `subst_free 3 rho_tm`（自由項並列代入）：各 $\rho_{\mathrm{tm}}(x)$ は $(m, n) = (0, 0)$ で整形式（軸1, 3のみ使用）。$k_3 = 0$ の3モード $(0,0,0,0), (1,0,0,0), (1,1,0,0)$ は $O(1)$ スキップされ、進入する $k_3 = 1$ の2モード $(1,0,1,0), (1,1,1,0)$ はいずれも $k_1 = 1 \land k_3 = 1$ を満たすため、$\rho_{\mathrm{tm}}(x)$ の代入で遮断軸（軸2または軸4）の変数が混入することは決してない。
3. `sub 2 s c`（局所ステージ代入）：実引数ステージ $s$ は $\sigma = 1$（軸0, 1, 2のみ使用）。$k_2 = 0$ の3モード $(0,0,0,0), (1,0,0,0), (1,0,1,0)$ は $O(1)$ スキップされ、進入する $k_2 = 1$ の2モード $(1,1,0,0), (1,1,1,0)$ はいずれも $k_1 = 1 \land k_2 = 1$ を満たすため、自由ステージを含む $s$ を多相テンプレートシール $(1, 1, 0, 0)$ に具体化代入してもバリア突破は一切起きない。
4. `subst_free 1 rho_stg`（自由ステージ並列代入）：各 $\rho_{\mathrm{stg}}(x)$ は $m = 0, \sigma = 1$（軸0, 1のみ使用）。$k_1 = 0$ の $(0,0,0,0)$ は $O(1)$ スキップされ、進入する $k_1 = 1$ の4モードはすべて軸1を許容する。 $\square$

---

## 4. 単一関数 `sub` と `splice_coord` による2次元引き上げ交換律

葉座標の接合演算 `splice_coord hd hd_p` を

$$\mathrm{splice\_coord}\big((s_h, a_h, i_h, \mathit{off}_h),\; (s_p, a_p, i_p, \mathit{off}_p)\big) \;:=\; \big(s_p + (2 \stackrel{.}{-} s_h)s_h,\;\; a_p,\;\; i_p,\;\; \mathit{off}_p + \mathit{off}_h\big)$$

と定め、局所軸 $\mathrm{ax} \in \{2, 4\}$ の単一代入 `sub ax p c t` を初期深さベクトル $(\Delta_2, \Delta_4) := (\chi_{=2}(\mathrm{ax})\cdot c,\ \chi_{=4}(\mathrm{ax})\cdot c)$ から開始して各セル（$k_{\mathrm{ax}} = 1$）で $(\Delta_2 + \mathrm{pos}(d_s),\ \Delta_4 + \mathrm{pos}(d_t))$ と更新し、$a_h = \mathrm{ax} \land i_h = \Delta_{\mathrm{ax}}$ の葉に $p' := \mathrm{lift}_2(\Delta_2, 0)(\mathrm{lift}_4(\Delta_4, 0)(p))$ を接合する関数とする。

**命題 4.1（異軸代入交換律の検算）**：
$\mathcal{H}_{\mathrm{scoped}}(1, l_1, m, l_3, n, s) = 0$（ステージ $s$）および $\mathcal{H}_{\mathrm{scoped}}(0, l_1, m, l_3, n, P) = 0$（項 $P$）と、両局所束縛の下にある項 $\mathcal{H}_{\mathrm{scoped}}(0, l_1, m+1, l_3, n+1, M) = 0$ に対し、

$$\mathrm{sub}_4\big(P,\; 0,\; \mathrm{sub}_2(s,\; 0,\; M)\big) \;=\; \mathrm{sub}_2\big(s,\; 0,\; \mathrm{sub}_4(\mathrm{lift}_2(1, 0, P),\; 0,\; M)\big)$$

が構文等号として厳密に成り立つ。

*検算*：
$M$ 内の深さ $(d_s, d_t)$ にある葉 $h$ を考える。
- $h = \mathsf{bv}_{\mathrm{tm}}(d_t)$（$M$ の対象項変数）のとき：
  - 左辺：`sub_2` は $a_h = 4 \neq 2$ より $h$ を素通りし、続く `sub_4(P, 0, -)` が $\mathrm{lift}_2(d_s, 0)(\mathrm{lift}_4(d_t, 0)(P))$ を接合する。
  - 右辺：`sub_4(lift_2(1, 0, P), 0, M)` が $\mathrm{lift}_2(d_s, 0)(\mathrm{lift}_4(d_t, 0)(\mathrm{lift}_2(1, 0, P))) = \mathrm{lift}_4(d_t, 0)(\mathrm{lift}_2(d_s + 1, 0)(P)) = (\mathrm{lift}_2(d_s, 0)(\mathrm{lift}_4(d_t, 0)(P)))^{\uparrow_2 1}_{d_s}$ を接合し、外側の `sub_2(s, 0, -)` が深さ $d_s$ で作用して $\mathrm{sub}_2(s, d_s, (-)^{\uparrow_2 1}_{d_s})$ により引き上げを厳密キャンセルし、左辺と一致する。
- $h = \mathsf{bv}_{\mathrm{stg}}(d_s)^{+r}$（または $\mathcal{U}(\mathsf{bv}_{\mathrm{stg}}(d_s)^{+r})$）のとき：
  - 左辺：`sub_2` が $\mathrm{lift}_2(d_s, 0)(s)^{+r}$ を接合し、ステージ座標は軸4の変数を含まないため外側の `sub_4` は恒等通過する。
  - 右辺：`sub_4` は $a_h = 2 \neq 4$ より素通りし、外側の `sub_2` が同じく $\mathrm{lift}_2(d_s, 0)(s)^{+r}$ を接合して左辺と一致する。 $\square$

---

## 5. $\omega^2$ 両側区間順序における共通定数極限上界の成立

天井 $\top$ を廃し、すべてのステージ区間宣言 $(v : L \prec_{\mathit{lim}} U)$ の上界 $U$ を純粋な $\omega^2$ ステージ座標（$\mathcal{H}_{\mathrm{scoped}}(1, 1, m, 1, 0, U) = 0$）としたことで、両側区間＋極限指定 $\mathit{lim} \in \{0, 1\}$ を持つ拡張環境 $(\Gamma_{\mathrm{stg}} \mid \Sigma)$ 上でも、オリジナル `v-ln-dtt` と同じ定数極限上界定理が成立する。

**定理 5.1（開文脈での定数 tier 上界 `stage_upper_bound`）**：
整形式ステージ環境 $\vdash (\Gamma_{\mathrm{stg}} \mid \Sigma)\ \mathrm{sctx}$（各宣言が $\mathrm{Inhabited}(\mathit{lim}, L, U)$ を満たす環境）のもとで、任意の整形式ステージ $s$ に対し、ある自然数 $t \in \mathbb{N}$ が存在して $\Gamma_{\mathrm{stg}} \mid \Sigma \vdash s < \underline{\omega \cdot t}$ が成り立つ。

*証明*：$(\Gamma_{\mathrm{stg}} \mid \Sigma)$ の長さと $s$ の構造に関する帰納法。
- $s = \underline{\omega \cdot t_0 + \mathit{off}}$ のとき：$t := t_0 + 1$ ととれば、任意の妥当評価で $\omega \cdot t_0 + \mathit{off} < \omega \cdot (t_0 + 1)$。
- $s = v^{+\mathit{off}}$（$v$ は宣言 $(L \prec_{\mathit{lim}} U)$ を持つ自由または局所ステージ変数）のとき：帰納法の仮定より環境導入時点で $U < \underline{\omega \cdot t_U}$（弱化後も不変）。任意の妥当評価で $\llbracket v \rrbracket < \llbracket U \rrbracket < \omega \cdot t_U$ より $\mathrm{tier}(\llbracket v \rrbracket) < t_U$、したがって有限後者 $\llbracket v^{+\mathit{off}} \rrbracket = \llbracket v \rrbracket + \mathit{off}$ も同じ tier に留まり $\llbracket v^{+\mathit{off}} \rrbracket < \omega \cdot t_U$ を満たす！ $\square$

（注：$v < \underline{\omega \cdot t_U}$ ならば $v$ の tier がすでに $t_U$ 未満であるため、任意の有限オフセット $+\mathit{off}$ を足しても同じ $\underline{\omega \cdot t_U}$ 未満に収まる。これより任意の2ステージ $s_1, s_2$ に対して $\max(t_1, t_2)$ をとるだけで共通上界 $\underline{\omega \cdot \max(t_1, t_2)}$ が直ちに得られ、`h-decl-pi` の単一ステージ閉包のもとで `type_validity` が無条件に成立する。）

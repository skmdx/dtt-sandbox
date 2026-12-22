# 直交4軸・5基底算術セル・テープ依存型理論 $\mathbf{V}^{\mathrm{Tape}}_{\mathrm{LN},\Box} + \mathcal{M}_{(\mathbb{D} \times \mathbb{N})^2}$ 完全仕様書

オリジナルである `skmdx/v-ln-dtt`（直交2軸区間束縛様相依存型理論 $\mathbf{V}^\Pi_{\mathrm{LN},\Box} + \mathcal{M}_{\mathbb{D} \times \mathbb{N}}$）の4つの設計核——
1. **`abs` なし・$\alpha$ 同値なし・独立 $(\xi)$ 規則なし**
2. **自由パラメータのシフト完全ゼロ（$\mathbb{Z}$-torsor パラメトリシティ）**
3. **$\omega^2$ 強累積 Russell 宇宙と2規則 `Cumul`**
4. **公理ゼロ前層様相意味論**

——および旧セル・テープ案（`tape_syntax.md`）の「カスタム直和型ゼロ・`bool` フィールドゼロの1次元セル・テープ構文と多項式ハミルトニアン $\mathcal{H} = 0$」を受け継ぎつつ、旧案に内在していた非対称性と7つの構造的欠陥、および判断規則の手書き爆発を**部品の追加ではなく部品の削減と対称化**によって一挙に解消した再統合体系 **$\mathbf{V}^{\mathrm{Tape}}_{\mathrm{LN},\Box} + \mathcal{M}_{(\mathbb{D}_{\mathrm{stg}} \times \mathbb{N}_{\mathrm{stg}}) \times (\mathbb{D}_{\mathrm{tm}} \times \mathbb{N}_{\mathrm{tm}})}$** の完全仕様を記述します。

---

## 1. 3世代アーキテクチャ対照表（Original vs. Previous Draft vs. Unified）

| 設計領域 | オリジナル：`skmdx/v-ln-dtt` | 旧セル・テープ案：`tape_syntax.md` | **再統合仕様：$\mathbf{V}^{\mathrm{Tape}}_{\mathrm{LN},\Box}$（本仕様）** | 再統合による簡素化と穴の解消 |
| --- | --- | --- | --- | --- |
| **1. スコープ座標空間** | 2軸：$\mathbb{D} \times \mathbb{N}$（レベルも項も同居） | 3軸：$\mathbb{D} \times \mathbb{N}_{\mathrm{stg}} \times \mathbb{N}_{\mathrm{tm}}$（自由軸のみステージと項が同居） | **直交4軸（$2 \times 2$ 行列）：$(\mathbb{D}_{\mathrm{stg}} \times \mathbb{N}_{\mathrm{stg}}) \times (\mathbb{D}_{\mathrm{tm}} \times \mathbb{N}_{\mathrm{tm}})$** | 自由軸でのステージ／項衝突（Major 5）と `NoBound` 回避補題が完全消滅 |
| **2. 原子座標 `Coord`** | 変数と定数が別構成子 | 3フィールド `(ax, idx, off)` ＋ 負のマジック定数 $i = -2\,(\star), -1\,(\top)$ | **4フィールド `(sort, ax, idx, off)`**（負のマジック定数 **0個**） | 偶数軸 $\{0,2,4\}$ は $i \ge 0$、奇数軸 $\{1,3\}$ は $i \in \mathbb{Z}$ の偶奇対称に統一 |
| **3. 宇宙 $\mathcal{U}(s)$ の表現** | 単項演算ノード `TUOp phi UUniv k` | 末尾専用セル `cell_univ` ($r=3$) ＋ 終端ダミー座標 `c_star` | **0セル葉 `Node [] (Coord 1 a i off)` に直接吸収** | `cell_univ`・`c_star`・$r=3$・宇宙後続セルのキメラ状態が構造的に消滅 |
| **4. 基底セルの総数** | `tm` 7構成子 ＋ 列挙型 | 8種（`stage`, `decl`, `univ`, `seal`, `estage`, `egen`, `earg`, `eterm_gc`） | **5種のみ：$\mathbb{Z}^2$ 十字ポリトープ $\{( \pm 1,0 ), ( 0,\pm 1 ), ( 0,0 )\}$** | すべての妥当セルで **$S = d_s^2 + d_t^2 = K$** が成立し、`r` も $\{1, 2\}$ の2値のみに縮約 |
| **5. ステージ天井と $\Pi$ 閉包** | 上界 $u < \omega^2$ のみ（単一レベル閉包・共通上界あり） | 天井 $\top = \omega^2$ を追加しつつ単一レベル閉包を維持（Type Validity 破綻） | **$\top$ を撤去した純粋 $\omega^2$ 両側区間束縛 $(L \prec_{\mathit{lim}} U)$** | `max` なし・超ソート例外なしで両側区間多相と `stage_upper_bound`・Type Validity が両立 |
| **6. 空引数 GC セルと正規形** | なし（通常の関数適用のみ） | `cell_egen` / `cell_eterm_gc`（閉環境で `unlift = None` 停止し Canonicity 崩壊） | **空引数負セルを撤去（全負セルが実引数1個を保持し全域 `sub` で簡約）** | 閉じた幽霊正規形と `unlift` 保留分岐が消滅し、Canonicity と全域対消滅を回復 |
| **7. $O(1)$ シールのモード束** | 2種：`SLocal`, `STotal` | 非単調を含む7種（`WfCtx` 破綻および `sub` のシール素通りバリア突破が発生） | **Birkhoff の下方閉5モード分配束**（多相テンプレート $(1,1,0,0)$ を含む） | 4本の2次等式のみで制限環境の無条件 `WfCtx` と全4軸代入のバリア突破ゼロが同時成立 |
| **8. ハミルトニアン $\mathcal{H} = 0$** | 論理述語 `wf_raw /\ lc_at` | $\mathcal{H}_{\mathrm{bound}}$ の符号バグで $\mathcal{U}_0$ が違法化；$\mu_{\mathrm{off}}, \mu_{\mathrm{up}}, \chi_\star$ が複雑 | **ステップ補助関数ゼロの多項式＋線形 `monus` 式（`lia` 自動決定可能）** | 副次枝ソートモードが単項式 $\sigma_{\mathrm{arg}} = d_s^2 \in \{0,1\}$ に潰れ、欠落拘束がゼロになる |
| **9. スコープ変換と単一代入** | 軸・構成子別実装 | 1軸閾値のみの `sub ax`（`sub_tm` が `cell_stage` を跨ぐと局所ステージ変数を捕獲） | **無分岐接合 `splice_coord` ＋ 2次元局所深さ $(\Delta_2, \Delta_4)$ 引き上げ単一 `sub`** | ステージ・宇宙ヘッド・項変数の全4軸代入が1組のコードで異軸捕獲ゼロ・完全可換に動作 |
| **10. 並列簡約と合流性** | `pstep` 10規則 ＋ `compl` | ボトムアップ連鎖消滅と GC 保留タイミングが未分離 | **4規則 `pstep` ＋ 元テープ隣接双極子のみを縮約する15行 `compl` / `op_step`** | Rocq の構造的停止検査を無加工で通過し、Tait–Martin-Löf 三角性質が4ケース帰納法で完結 |
| **11. 型判断と定義的等式の核** | `WfCtx` 4 ＋ `HasType` 9 ＋ `DefEq` 10（＋ `NoBound`/`admissible`） | 仮想構成子ごとに手書き展開（`HasType` 12 ＋ `DefEq` 多数） | **セル電荷駆動の極小核：`WfCtx` 4規則・`HasType` 6規則・`DefEq` 7規則** | `HeadType`・`dual_elim`・`step_ctx`・`eta_expand` によりステージと項の重複規則が全廃 |
| **12. 前層様相意味論** | 4モード格子 $\mathcal{M}_{\mathbb{D} \times \mathbb{N}}$ | 3軸8モード立方体 $\mathcal{M}_{\mathbb{D} \times \mathbb{N}^2}$ | **直積平方16モード超立方体 $\mathcal{M}_{(\mathbb{D} \times \mathbb{N})^2} \cong \mathcal{M}_{\mathbb{D} \times \mathbb{N}} \times \mathcal{M}_{\mathbb{D} \times \mathbb{N}}$** | オリジナル `Modalities.v` の4モード前層構造を2コピー直積するだけで全随伴・様相則が導出 |

---

## 2. $2 \times 2$ 直交座標空間と4フィールド原子表現 `Coord`

### 2.1 直交4軸スコープ空間 $(\mathbb{D}_{\mathrm{stg}} \times \mathbb{N}_{\mathrm{stg}}) \times (\mathbb{D}_{\mathrm{tm}} \times \mathbb{N}_{\mathrm{tm}})$

変数スコープを「ソート（ステージ vs. 項・型）」と「束縛規律（外側自由 torsor $\mathbb{D}$ vs. 内側局所スタック $\mathbb{N}$）」の直積に分解します。状態は4つ組 $(i_s, m, i_t, n) \in \mathbb{D}_{\mathrm{stg}} \times \mathbb{N}_{\mathrm{stg}} \times \mathbb{D}_{\mathrm{tm}} \times \mathbb{N}_{\mathrm{tm}}$ で添字づけられます。

- **軸 $0$（定数順序数軸）**：文脈に依存しない $\omega^2$ 順序数定数 $\underline{\omega \cdot t + \mathit{off}}$（$t, \mathit{off} \in \mathbb{N}$）。
- **軸 $1$（自由ステージ軸 $\mathbb{D}_{\mathrm{stg}}$）**：原点を持たない順序付き $\mathbb{Z}$-torsor。利用可能な自由ステージパラメータは $x < i_s$。
- **軸 $2$（局所ステージ軸 $\mathbb{N}_{\mathrm{stg}}$）**：現在開いている `cell_stage` 束縛の個数 $m \in \mathbb{N}$。有効 index は $0 \le j < m$。
- **軸 $3$（自由項・型軸 $\mathbb{D}_{\mathrm{tm}}$）**：原点を持たない順序付き $\mathbb{Z}$-torsor。利用可能な自由項パラメータは $x < i_t$。
- **軸 $4$（局所項・型軸 $\mathbb{N}_{\mathrm{tm}}$）**：現在開いている `cell_decl` 束縛の個数 $n \in \mathbb{N}$。有効 index は $0 \le y < n$。

特に **$(m, n) = (0, 0)$** が両ソートともに未束縛局所変数を持たない Locally Closed 境界であり、**偶数軸 $\{0, 2, 4\}$ はすべて非負整数領域（$i \ge 0$）、奇数軸 $\{1, 3\}$ はすべてアフィン torsor 領域（$i \in \mathbb{Z}$、公開演算は $x + k$ と $y - x$ のみ）**という偶奇対称性を持ちます。

### 2.2 宇宙 $\mathcal{U}(s)$ を統合した4フィールド純数値レコード `Coord`

すべての0セル原子式（ステージ式・Russell 宇宙分類子・自由／局所項変数）を単一の4フィールド純数値レコードで表現します。

$$\mathrm{Coord} \;:=\; \{\; \mathrm{co\_sort} : \mathbb{N},\quad \mathrm{co\_axis} : \mathbb{N},\quad \mathrm{co\_index} : \mathbb{Z},\quad \mathrm{co\_offset} : \mathbb{N} \;\}$$

| `co_sort` ($s$) | `co_axis` ($a$) | `co_index` ($i$) | `co_offset` ($\mathit{off}$) | 表す対象 | コンストラクタ記法 |
| :---: | :---: | :---: | :---: | --- | --- |
| $0$（ステージ原子） | $0$ | $t \ge 0$ | $k \ge 0$ | 順序数定数ステージ $\underline{\omega \cdot t + k}$ | `c_ord t k` |
| $0$（ステージ原子） | $1$ | $x \in \mathbb{Z}$ | $k \ge 0$ | 自由ステージパラメータ後者 $(\mathsf{fv}_{\mathrm{stg}}(x))^{+k}$ | `c_fstg x k` |
| $0$（ステージ原子） | $2$ | $j \ge 0$ | $k \ge 0$ | 局所ステージ変数後者 $(\mathsf{bv}_{\mathrm{stg}}(j))^{+k}$ | `c_bstg j k` |
| $1$（Russell 宇宙） | $0$ | $t \ge 0$ | $k \ge 0$ | 定数宇宙 $\mathcal{U}(\underline{\omega \cdot t + k})$ | `c_univ (c_ord t k)` |
| $1$（Russell 宇宙） | $1$ | $x \in \mathbb{Z}$ | $k \ge 0$ | 自由ステージ宇宙 $\mathcal{U}((\mathsf{fv}_{\mathrm{stg}}(x))^{+k})$ | `c_univ (c_fstg x k)` |
| $1$（Russell 宇宙） | $2$ | $j \ge 0$ | $k \ge 0$ | 局所ステージ宇宙 $\mathcal{U}((\mathsf{bv}_{\mathrm{stg}}(j))^{+k})$ | `c_univ (c_bstg j k)` |
| $2$（項・型変数） | $3$ | $x \in \mathbb{Z}$ | $0$ | 自由項・型パラメータ $\mathsf{fv}_{\mathrm{tm}}(x)$ | `c_ftm x` |
| $2$（項・型変数） | $4$ | $y \ge 0$ | $0$ | 局所項・型束縛変数 $\mathsf{bv}_{\mathrm{tm}}(y)$ | `c_btm y` |

任意のステージ座標 $s$（`co_sort = 0`）とその Russell 宇宙ヘッド $\mathcal{U}(s)$（`co_sort = 1`）は `(co_axis, co_index, co_offset)` の3成分を完全に共有するため、軸1・軸2に対する引き上げ・代入は `co_axis` の一致を見るだけでステージ引数と宇宙ヘッド $\mathcal{U}(s)$ の双方を単一のコードで同時に更新します。

---

## 3. $\mathbb{Z}^2$ 十字ポリトープの5基底セルと1次元セル・テープ構文

### 3.1 9フィールド純数値レコード `Cell` と単一容器 `Node`

$$\mathrm{Cell}(T) \;:=\; \{\; r : \mathbb{N},\;\; k_1, k_2, k_3, k_4 : \mathbb{N},\;\; d_s, d_t : \mathbb{Z},\;\; L : \mathbb{N},\;\; \mathit{args} : \mathrm{list}\ T \;\}$$

$$\mathrm{tm} \;::=\; \mathrm{Node}\big(\mathit{cells} : \mathrm{list}\ (\mathrm{Cell}(\mathrm{tm})),\;\; \mathit{head} : \mathrm{Coord}\big)$$

セル先頭追加を $c \triangleright \mathrm{Node}(\mathit{cs}, \mathit{hd}) := \mathrm{Node}(c :: \mathit{cs}, \mathit{hd})$（Rocq 記法 `c |> t`）と記します。

### 3.2 5種の標準基底セルと双極子変換演算

すべての整形式セルは、電荷変位ベクトル $(d_s, d_t) \in \mathbb{Z}^2$ の $L^1$ 単位球（5点十字ポリトープ）と1対1に対応します。

| 基底セル名 | ロール $r$ | マスク $(k_1, k_2, k_3, k_4)$ | 電荷変位 $(d_s, d_t)$ | 極限 $L$ | 副次枝 `args` | 型理論的意味 |
| --- | :---: | :---: | :---: | :---: | :---: | --- |
| **`cell_stage`** | $1$ or $2$ | $(1, 1, 1, 1)$ | $(+1,\ 0)$ | $0$ or $1$ | $U :: [s_1, \dots, s_k]$ | 両側区間ステージ束縛（$r=1$: 多相 $\Lambda$、$r=2$: 多相 $\Pi$、$L=1$: 極限ステージ限定） |
| **`cell_estage`** | $1$ | $(1, 1, 1, 1)$ | $(-1,\ 0)$ | $0$ | $[s]$ | ステージ具体化適用（軸2の index $0$ にステージ $s$ を代入） |
| **`cell_decl`** | $1$ or $2$ | $(1, 1, 1, 1)$ | $(0,\ +1)$ | $0$ | $[A]$ | 項・型束縛（$r=1$: $\lambda(x:A)$、$r=2$: $\Pi(x:A)$） |
| **`cell_earg`** | $1$ | $(1, 1, 1, 1)$ | $(0,\ -1)$ | $0$ | $[P]$ | 関数適用（軸4の index $0$ に実引数項 $P$ を代入） |
| **`cell_seal`** | $1$ | 下方閉5モード（$K=0$） | $(0,\ 0)$ | $0$ | $[\;]$ | 透過 $O(1)$ スコープ遮断シール（第4.2節の Birkhoff 5モード束） |

正電荷セル $c$（$Q = d_s + d_t = +1$）上の基本代数変換として、ロール置換 `with_role r' c` と**双対負セル生成**

$$\mathrm{dual\_elim}(c, P) \;:=\; \mathrm{mkCell}\big(1,\; 1, 1, 1, 1,\; -d_s(c),\; -d_t(c),\; 0,\; [P]\big)$$

を定義すると、`dual_elim (cell_decl 2 A) P = cell_earg P` および `dual_elim (cell_stage 2 ...) s = cell_estage s` が定義上厳密に一致します。また、未平坦化 $\Pi$ と非末尾宇宙はデータ構造上表現不能であり、構文定義から自動消滅します。

---

## 4. 無分岐多項式・`monus` ハミルトニアン $\mathcal{H} = 0$ と5モードシール束

自然数の切り捨て減算を $a \stackrel{.}{-} b := \max(0, a - b)$、整数の非負切り捨てを $\mathrm{pos}(z) := \mathrm{Z.to\_nat}(z) = \max(0, z)$、自然数の等値指示関数を $\chi_{=c}(a) := 1 \stackrel{.}{-} ((a \stackrel{.}{-} c) + (c \stackrel{.}{-} a)) \in \{0, 1\}$ とします。

### 4.1 原子座標ハミルトニアン $\mathcal{H}_{\mathrm{coord}}(h) = 0$

$$\begin{aligned}
\mathcal{H}_{\mathrm{coord}}(s, a, i, \mathit{off}) \;:=\;& \big(s(s-1)(s-2)\big)^2 + \big(s(s-1)(a-3)(a-4)\big)^2 + \big((s-2)a(a-1)(a-2)\big)^2 \\
&+ \big((a-1)(a-3)\,\mathrm{pos}(-i)\big)^2 + \big(s(s-1)\,\mathit{off}\big)^2
\end{aligned}$$

### 4.2 Birkhoff の5モード下方閉シール束とセル・ハミルトニアン $\mathcal{H}_{\mathrm{cell}}(c) = 0$

4層環境 $(\Gamma_{\mathrm{stg}} \mid \Sigma \mid \Gamma_{\mathrm{tm}} \mid \Delta)$ の環境依存順序 $1 \prec \{2, 3\} \prec 4$ の下方閉部分集合は、4本の2次等式 $k_2(1 - k_1) = 0,\ k_3(1 - k_1) = 0,\ k_4(1 - k_2) = 0,\ k_4(1 - k_3) = 0$ で特徴づけられ、$K := k_1 k_2 k_3 k_4 = 0$ の解は以下の5モード分配束に一致します：
- **$(0, 0, 0, 0)$**：完全大域閉コンビネータシール（全4軸 $O(1)$ スキップ）
- **$(1, 0, 0, 0)$**：外側ステージ多相閉シール（$\Sigma, \Gamma_{\mathrm{tm}}, \Delta$ を $O(1)$ スキップ）
- **$(1, 1, 0, 0)$**：**多相テンプレートシール**（全項演算を $O(1)$ スキップしつつ、自由・局所ステージ具体化をバリア破壊ゼロで透過）
- **$(1, 0, 1, 0)$**：Locally Closed シール（両局所軸 $\Sigma, \Delta$ を $O(1)$ スキップ）
- **$(1, 1, 1, 0)$**：項局所閉シール（項の $(\beta)$ 簡約 `lift 4` / `sub 4` を $O(1)$ スキップ）

$A := |\mathit{args}|$、$S := d_s^2 + d_t^2$、$Q := d_s + d_t$ とおくと、5基底セル全体を厳密に分類するセル・ハミルトニアンは次で与えられます。

$$\begin{aligned}
\mathcal{H}_{\mathrm{cell}}(c) \;:=\;& \sum_{j=1}^4 \big(k_j(k_j - 1)\big)^2 + \big(L(L - 1)\big)^2 \\
&+ \big(k_2(1 - k_1)\big)^2 + \big(k_3(1 - k_1)\big)^2 + \big(k_4(1 - k_2)\big)^2 + \big(k_4(1 - k_3)\big)^2 \\
&+ (S - K)^2 + \big((r - 1)(r - 2)\big)^2 + \big((1 - Q)(r - 1)\big)^2 + \big(L(d_s - 1)\big)^2 \\
&+ \big((1 - S)A\big)^2 + \big(S(1 \stackrel{.}{-} A)\big)^2 + \big(S(d_s - 1)(A - 1)\big)^2
\end{aligned}$$

### 4.3 全木スコープ・ハミルトニアン $\mathcal{H}_{\mathrm{scoped}}(\sigma, l_1, m, l_3, n, t) = 0$

$$\mathcal{H}_{\mathrm{bound}}(l_1, m, l_3, n, h) \;:=\; \chi_{=1}(a)(1 \stackrel{.}{-} l_1) + \chi_{=2}(a)\big((\mathrm{pos}(i) + 1) \stackrel{.}{-} m\big) + \chi_{=3}(a)(1 \stackrel{.}{-} l_3) + \chi_{=4}(a)\big((\mathrm{pos}(i) + 1) \stackrel{.}{-} n\big)$$

各セル通過時の副次枝ソートモードは単項式 $\sigma_{\mathrm{arg}}(c) := \mathrm{pos}(d_s^2) \in \{0, 1\}$ で定まり、継続テープへのスコープ状態はアフィン変換

$$(l'_1,\; m',\; l'_3,\; n') \;:=\; \big(k_1 l_1,\;\; k_2 m + \mathrm{pos}(d_s),\;\; k_3 l_3,\;\; k_4 n + \mathrm{pos}(d_t)\big)$$

で更新され、葉 `Node [] hd` で $(1 \stackrel{.}{-} \sigma)(1 \stackrel{.}{-} s_{\mathit{hd}}) + \sigma \cdot s_{\mathit{hd}} = 0$ により期待ソートとの整合が検査されます。

---

## 5. 4軸統一スコープ代数と非連鎖双極子並列簡約

1. **無分岐座標接合 `splice_coord` と2次元引き上げ単一 `sub`**：
   $$\mathrm{splice\_coord}(\mathit{hd}, \mathit{hd}_p) \;:=\; \big(s_p + (2 \stackrel{.}{-} s_h)s_h,\;\; a_p,\;\; i_p,\;\; \mathit{off}_p + \mathit{off}_h\big)$$
   局所代入 `sub ax p cutoff t`（$\mathrm{ax} \in \{2, 4\}$）は $k_{\mathrm{ax}} = 0$ のシールを $O(1)$ スキップし、$k_{\mathrm{ax}} = 1$ のセルで2次元局所深さ $(\Delta_2, \Delta_4) \mapsto (k_2 \Delta_2 + \mathrm{pos}(d_s),\ k_4 \Delta_4 + \mathrm{pos}(d_t))$ を同時追跡し、一致葉で $\mathrm{lift}_2(\Delta_2, 0)(\mathrm{lift}_4(\Delta_4, 0)(p))$ を連接します。自由パラメータ並列代入 `subst_free ax rho t`（$\mathrm{ax} \in \{1, 3\}$）はシフト完全ゼロで $k_{\mathrm{ax}} = 0$ を $O(1)$ スキップします。
2. **4規則並列簡約 `pstep` と極大開発 `compl` / 実行時評価器 `op_step`**：
   `ps_head`・`ps_cell`・`ps_seal_out`・`ps_beta` の4規則のみで全計算を定義します。`compl` は元の未簡約テープで `peel_pos ax orig_m <> None` を満たす隣接双極子のみを1回縮約することで連鎖消滅を防ぎ、Tait–Martin-Löf の三角性質 `pstep t u -> pstep u (compl t)` と合流性を保証します。

---

## 6. セル電荷駆動の極小判断核（`WfCtx` 4規則・`HasType` 6規則・`DefEq` 7規則）

旧案や第1版実装のように仮想コンストラクタごとに型規則と合同規則を手書き展開する代わりに、**セル自身の電荷 $(d_s, d_t)$ とハミルトニアン遷移の持ち上げ**によって判断層全体を最小核へと統合します（完全な Rocq 定義と旧個別規則の導出証明は `theories/CoreSpec.v` 第6〜9節参照）。

### 6.1 単一環境レコード `Ctx` とハミルトニアン遷移の持ち上げ `step_ctx`

4層環境を単一レコード $C = (\Gamma_{\mathrm{stg}}, i_s;\ \Sigma, m;\ \Gamma_{\mathrm{tm}}, i_t;\ \Delta, n) : \mathrm{Ctx}$ にまとめ、変数参照を2つの型多相関数 `lookup_free`・`lookup_local` に統一します。ステージ区間宣言 $d = (\mathit{lim}, U, L)$ の標準セル埋め込みを $\mathrm{stage\_cell}(r, d)$ とします。

第4.3節のハミルトニアンのアフィン更新 $(k_1 l_1,\ k_2 m + \mathrm{pos}(d_s),\ k_3 l_3,\ k_4 n + \mathrm{pos}(d_t))$ をそのまま文脈 $C$ へ持ち上げた単一の文脈遷移関数

$$\mathrm{step\_ctx}(c, C) \;:=\; \mathrm{push\_local}\big(c,\; \mathrm{project\_ctx}(c, C)\big)$$

を定めると、**5種すべての基底セルにおいて $c \triangleright M$ の継続テープ $M$ が住む文脈は例外なく $\mathrm{step\_ctx}(c, C)$ に一致します**（`stage_cell` は $\Sigma$ 拡張＋$\Delta$ の軸2引き上げ、`cell_decl` は $\Delta$ 拡張、`cell_estage`/`cell_earg` は恒等 $C$、`cell_seal` はマスク射影 $\mathrm{project\_ctx}(c, C)$）。

### 6.2 4規則 `WfCtx`・2規則補助対 `WfDom`/`WfArg`・6規則 `HasType`

2規則累積部分型 `Cumul C A B`（`cum_conv` と `cum_u`）および0セル葉の分類表 `HeadType C hd T`（$s=1$: 宇宙 $\mathcal{U}(s_1) : \mathcal{U}(s_2)$、$(s,a)=(2,3)$: 無変換自由項参照、$(s,a)=(2,4)$: 軸4引き上げ局所項参照）のもとで、環境と項の型付けは以下の極小相互帰納ブロックのみで完結します。

1. **正セル・ドメイン妥当性 `WfDom C c s_dom`（2規則：`dom_stg`, `dom_tm`）と双対実引数適合 `WfArg C P c`（2規則：`arg_stg`, `arg_tm`）**：
   - `dom_stg`：$\vdash C\ \mathrm{ctx} \land \mathrm{Inhabited}(C, d) \implies \mathrm{WfDom}(C,\ \mathrm{stage\_cell}(2, d),\ U_d)$
   - `dom_tm`：$C \vdash A : \mathcal{U}(s) \implies \mathrm{WfDom}(C,\ \mathsf{decl}_2(A),\ s)$
   - `arg_stg`：$\vdash C\ \mathrm{ctx} \land s \in_C d \implies \mathrm{WfArg}(C,\ \mathrm{tm\_stage}(s),\ \mathrm{stage\_cell}(2, d))$
   - `arg_tm`：$C \vdash P : A \implies \mathrm{WfArg}(C,\ P,\ \mathsf{decl}_2(A))$
2. **環境形成 `WfCtx C`（4規則）**：
   - `ctx_emp`（空環境）、`ctx_pad`（$m=n=0$ での両 torsor 空スロット拡張）、`ctx_free`（$m=n=0$ での `WfDom` に沿った自由軸拡張 `push_free c C`）、`ctx_local`（任意の $(m,n)$ での `WfDom` に沿った局所軸拡張 `push_local c C`）。
   - この4規則上の直接帰納法だけで、別個の `WfStageCtx` を定義することなく妥当ステージ評価の存在・非反射律 $\neg(s < s)$・定数極限上界定理 `stage_upper_bound`・シール射影整形式性 `seal_ctx` がすべて導出されます。
3. **純粋 fibrant 型付け `HasType C t T`（6規則 — セル・テープの幾何形状と1対1対応）**：
   - **`h_head`（全0セル葉）**：$\vdash C\ \mathrm{ctx} \land \mathcal{H}_{\mathrm{coord}}(\mathit{hd}) = 0 \land \mathrm{HeadType}(C, \mathit{hd}, T) \implies C \vdash \mathrm{Node}([], \mathit{hd}) : T$
   - **`h_lam`（全正電荷抽象 $Q=+1, r=1$）**：$\mathrm{WfDom}(C, c, s_{\mathrm{dom}}) \land (\mathrm{push\_local}(c, C) \vdash B : \mathcal{U}(s_{\mathrm{cod}})) \land (\mathrm{push\_local}(c, C) \vdash M : B) \implies C \vdash (\mathrm{with\_role}(1, c) \triangleright M) : (c \triangleright B)$
   - **`h_pi`（全正電荷依存積 $Q=+1, r=2$）**：$\mathrm{WfDom}(C, c, s_{\mathrm{dom}}) \land (C \vdash s_{\mathrm{dom}} \le s) \land (\mathrm{push\_local}(c, C) \vdash B : \mathrm{lift}_2(\mathrm{pos}(d_s(c)), 0, \mathcal{U}(s))) \implies C \vdash (c \triangleright B) : \mathcal{U}(s)$
   - **`h_elim`（全負電荷除去 $Q=-1, r=1$）**：$(C \vdash M : (c \triangleright B)) \land \mathrm{WfArg}(C, P, c) \implies C \vdash (\mathrm{dual\_elim}(c, P) \triangleright M) : \mathrm{sub}(\mathrm{pos\_axis}(c), P, 0, B)$
   - **`h_seal`（全5モード中性シール $Q=0, K=0$）**：$\vdash C\ \mathrm{ctx} \land \mathcal{H}_{\mathrm{cell}}(c) = 0 \land \mathrm{is\_seal}(c) \land (\mathrm{project\_ctx}(c, C) \vdash T : \mathcal{U}(s)) \land (\mathrm{project\_ctx}(c, C) \vdash E : T) \implies C \vdash (c \triangleright E) : T$
   - **`ty_cumul`（強累積変換）**：$(C \vdash M : A) \land (C \vdash A \preceq B) \land (C \vdash B : \mathcal{U}(s)) \implies C \vdash M : B$

さらに、ステージ束縛と項束縛を任意の順序で混在させたセル列 `cs` を一括処理する2規則述語 `WfSpine C cs s` により、多引数多相積 `pi_spine cs B` と多相関数 `lam_spine cs M`（`Id_poly_ty` や `I_poly_bounded` など）の型付けがそれぞれ1行の帰納法で導出されます。

### 6.3 7規則の統合定義的等式 `DefEq`（`step_ctx` 合同と両軸単一 `eta_expand`）

強累積宇宙下での Geuvers 反例（$\lambda(x:\mathcal{U}_0). ((\lambda(y:\mathcal{U}_1). y)\ x)$）による合流性崩壊を避けるため、`Conv` は型なし $(\beta)$＋シール展開に固定し、型付き $(\eta)$ とその合同閉包を以下の**7規則のフラットな帰納判断 `DefEq C M N T`**（Rocq 標準の `DefEq_ind` がそのまま生成され、`defeq_typed` が1行で成立）として定義します。

1. **`eq_conv`**：$C \vdash M : T \land C \vdash N : T \land M \simeq N \implies C \vdash M = N : T$（反射律 `eq_refl` と1ステップ簡約 `eq_pstep` を包含）
2. **`eq_sym`** / 3. **`eq_trans`** / 4. **`eq_cumul`**：対称・推移・強累積型変換
5. **`eq_eta`（両局所軸統合 $\eta$ 規則）**：
   任意の正 $\Pi$ セル $c$（$\mathcal{H}_{\mathrm{cell}}(c) = 0 \land r(c) = 2$）に対し、直近局所変数 $\mathrm{var0\_for}(c) := \mathrm{Node}([], \mathrm{mkCoord}(2 \cdot \mathrm{pos}(d_t(c)), \mathrm{pos\_axis}(c), 0, 0))$ を用いた単一展開式
   $$\eta_{\mathrm{expand}}(c, M) \;:=\; \mathrm{with\_role}(1, c) \triangleright \mathrm{dual\_elim}\big(c, \mathrm{var0\_for}(c)\big) \triangleright \mathrm{lift}(\mathrm{pos\_axis}(c), 1, 0, M)$$
   によって $C \vdash M : (c \triangleright B) \implies C \vdash \eta_{\mathrm{expand}}(c, M) = M : (c \triangleright B)$ を与えます（$n = 0$ で項 $\eta$ の引き上げがゼロになり、$m = 0$ でステージ $\eta$ の引き上げがゼロになります）。
6. **`eq_body`（全5セル共通の継続テープ合同規則）**：
   $$C \vdash (c \triangleright M) : T \;\land\; C \vdash (c \triangleright M') : T \;\land\; \mathrm{step\_ctx}(c, C) \vdash M = M' : U \;\implies\; C \vdash (c \triangleright M) = (c \triangleright M') : T$$
7. **`eq_arg`（副次枝項を持つ全セル `decl_1`, `decl_2`, `earg` 共通の引数合同規則）**：
   $$d_s(c) = 0 \;\land\; \mathit{args}(c) = [a] \;\land\; C \vdash (c \triangleright M) : T \;\land\; C \vdash (c[a'] \triangleright M) : T \;\land\; C \vdash a = a' : U \;\implies\; C \vdash (c \triangleright M) = (c[a'] \triangleright M) : T$$

旧14規則のセル別合同規則はすべて `eq_body` 単体（ステージ系・シール系）または `eq_trans (eq_body ...) (eq_arg ...)`（項束縛系・関数適用系）として1〜3行で完全に導出されます。

---

## 7. 直積平方16モード前層意味論 $\mathcal{M}_{(\mathbb{D} \times \mathbb{N})^2}$

外層様相意味論は、オリジナルの `theories/Modalities.v` で公理ゼロ検証済みの2軸4モード2-圏 $\mathcal{M}_{\mathbb{D} \times \mathbb{N}}$ の**厳密2-圏としての直積平方**

$$\mathcal{M}_{(\mathbb{D}_{\mathrm{stg}} \times \mathbb{N}_{\mathrm{stg}}) \times (\mathbb{D}_{\mathrm{tm}} \times \mathbb{N}_{\mathrm{tm}})} \;\cong\; \mathcal{M}_{\mathbb{D} \times \mathbb{N}} \;\times\; \mathcal{M}_{\mathbb{D} \times \mathbb{N}}$$

（16モード超立方体 $\{0, 1\}^4$）として即座に与えられ、そのうち内層の依存文脈順序 $1 \prec \{2, 3\} \prec 4$ と両立する5つの下方閉コモナド（$\Box_4$, $\Box_2 \circ \Box_4$, $\Box_3 \circ \Box_4$〔多相テンプレートシール〕, $\Box_2 \circ \Box_3 \circ \Box_4$, $\Box_{\mathrm{tot}}$）が構文上の5モード `cell_seal` と1対1に対応します。

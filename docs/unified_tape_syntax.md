# 直交4軸・5基底算術セル・テープ依存型理論 $\mathbf{V}^{\mathrm{Tape}}_{\mathrm{LN},\Box} + \mathcal{M}_{(\mathbb{D} \times \mathbb{N})^2}$ 完全仕様書

オリジナルである `skmdx/v-ln-dtt`（直交2軸区間束縛様相依存型理論 $\mathbf{V}^\Pi_{\mathrm{LN},\Box} + \mathcal{M}_{\mathbb{D} \times \mathbb{N}}$）の4つの設計核——
1. **`abs` なし・$\alpha$ 同値なし・独立 $(\xi)$ 規則なし**
2. **自由パラメータのシフト完全ゼロ（$\mathbb{Z}$-torsor パラメトリシティ）**
3. **$\omega^2$ 強累積 Russell 宇宙と2規則 `Cumul`**
4. **公理ゼロ前層様相意味論**

——および旧セル・テープ案（`tape_syntax.md`）の「カスタム直和型ゼロ・`bool` フィールドゼロの1次元セル・テープ構文と多項式ハミルトニアン $\mathcal{H} = 0$」を受け継ぎつつ、旧案に内在していた非対称性と7つの構造的欠陥を**部品の追加ではなく部品の削減と対称化**によって一挙に解消した再統合体系 **$\mathbf{V}^{\mathrm{Tape}}_{\mathrm{LN},\Box} + \mathcal{M}_{(\mathbb{D}_{\mathrm{stg}} \times \mathbb{N}_{\mathrm{stg}}) \times (\mathbb{D}_{\mathrm{tm}} \times \mathbb{N}_{\mathrm{tm}})}$** の完全仕様を記述します。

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
| **11. ステージ文脈の独立性** | `lctx`/`ictx` に項と混在（`NoBound` 必須） | $\Gamma$ に項とステージが混在 | **純粋ステージ文脈 `WfStageCtx (Gs \| Sg)` を `Typing` から完全分離** | 非反射律 $\neg(s < s)$・`Cumul` 推移律・`StageMap` が項や簡約に一切依存せず独立証明可能 |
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

任意のステージ座標 $s$（`co_sort = 0`）とその Russell 宇宙ヘッド $\mathcal{U}(s)$（`co_sort = 1`）は `(co_axis, co_index, co_offset)` の3成分を完全に共有します。そのため、軸1・軸2に対する引き上げ・代入は `co_axis` の一致を見るだけでステージ引数と宇宙ヘッド $\mathcal{U}(s)$ の双方を単一のコードで同時に更新します。

---

## 3. $\mathbb{Z}^2$ 十字ポリトープの5基底セルと1次元セル・テープ構文

### 3.1 9フィールド純数値レコード `Cell` と単一容器 `Node`

構文木からすべての直和タグと `bool` を排し、純数値直積レコード `Cell` と単一コンストラクタ `Node` のみで全構文を定義します。

$$\mathrm{Cell}(T) \;:=\; \{\; r : \mathbb{N},\;\; k_1, k_2, k_3, k_4 : \mathbb{N},\;\; d_s, d_t : \mathbb{Z},\;\; L : \mathbb{N},\;\; \mathit{args} : \mathrm{list}\ T \;\}$$

$$\mathrm{tm} \;::=\; \mathrm{Node}\big(\mathit{cells} : \mathrm{list}\ (\mathrm{Cell}(\mathrm{tm})),\;\; \mathit{head} : \mathrm{Coord}\big)$$

セル先頭追加を $c \triangleright \mathrm{Node}(\mathit{cs}, \mathit{hd}) := \mathrm{Node}(c :: \mathit{cs}, \mathit{hd})$（`prepend_cell`）と記します。テープ `Node [c_1; ...; c_p] head` は外側から内側へ1穴フレーム $c_1, \dots, c_p$ を順に積み、主スパインの底に原子葉 `head` を置いた Zipper 分解を表します。

### 3.2 5種の標準基底セル（十字ポリトープ $\{( \pm 1,0 ), ( 0,\pm 1 ), ( 0,0 )\}$）

すべての整形式セルは、局所ステージ・局所項の電荷変位ベクトル $(d_s, d_t) \in \mathbb{Z}^2$ の $L^1$ 単位球（原点と4方向単位ベクトルからなる5点十字ポリトープ）と1対1に対応します。

| 基底セル名 | ロール $r$ | マスク $(k_1, k_2, k_3, k_4)$ | 電荷変位 $(d_s, d_t)$ | 極限 $L$ | 副次枝 `args` | 型理論的意味 |
| --- | :---: | :---: | :---: | :---: | :---: | --- |
| **`cell_stage`** | $1$ or $2$ | $(1, 1, 1, 1)$ | $(+1,\ 0)$ | $0$ or $1$ | $U :: [s_1, \dots, s_k]$ | 両側区間ステージ束縛（$r=1$: 多相 $\Lambda$、$r=2$: 多相 $\Pi$、$L=1$: 極限ステージ限定） |
| **`cell_estage`** | $1$ | $(1, 1, 1, 1)$ | $(-1,\ 0)$ | $0$ | $[s]$ | ステージ具体化適用（軸2の index $0$ にステージ $s$ を代入） |
| **`cell_decl`** | $1$ or $2$ | $(1, 1, 1, 1)$ | $(0,\ +1)$ | $0$ | $[A]$ | 項・型束縛（$r=1$: $\lambda(x:A)$、$r=2$: $\Pi(x:A)$） |
| **`cell_earg`** | $1$ | $(1, 1, 1, 1)$ | $(0,\ -1)$ | $0$ | $[P]$ | 関数適用（軸4の index $0$ に実引数項 $P$ を代入） |
| **`cell_seal`** | $1$ | 下方閉5モード（$K=0$） | $(0,\ 0)$ | $0$ | $[\;]$ | 透過 $O(1)$ スコープ遮断シール（第4.2節の Birkhoff 5モード束） |

### 3.3 二重の構造的正規化（未平坦化 $\Pi$ と非末尾宇宙の同時消滅）

1. **自動 $\Pi$ 平坦化**：多引数依存積 $\Pi(x_1 : A_1)\Pi(x_2 : A_2). B$ は `cell_decl 2 A_1 :: cell_decl 2 A_2 :: cells(B)` という単一リストとしてのみ表現され、ステージ多相 $\Pi$ と項 $\Pi$ が混在する `Id_poly_ty(u)` も3セルの単一フラットリスト `[cell_stage 2 0 u []; cell_decl 2 (U(bstg 0)); cell_decl 2 (btm 0)]` となります。入れ子の純粋 $\Pi$ 木自体が存在しないため、`norm_pi` と `mk_pi` は定義から完全に消滅します。
2. **自動末尾宇宙終端**：Russell 宇宙 $\mathcal{U}(s)$ はセルではなくテープ底の `head`（`co_sort = 1`）に住むため、旧案で問題となった「宇宙セルの後ろにさらにセルが連なる非正規テープ」もデータ構造上表現不能となり、構文定義から完全に消滅します。

---

## 4. 無分岐多項式・`monus` ハミルトニアン $\mathcal{H} = 0$ と5モードシール束

自然数の切り捨て減算を $a \stackrel{.}{-} b := \max(0, a - b)$（Rocq の `Nat.sub`）、整数の非負切り捨てを $\mathrm{pos}(z) := \mathrm{Z.to\_nat}(z) = \max(0, z)$、自然数の等値指示関数を

$$\chi_{=c}(a) \;:=\; 1 \stackrel{.}{-} \big((a \stackrel{.}{-} c) + (c \stackrel{.}{-} a)\big) \;\in\; \{0, 1\}$$

と定めます（$\chi_{=c}(a) = 1 \iff a = c$、かつ $a \neq c \implies \chi_{=c}(a) = 0$ が任意の $a, c \in \mathbb{N}$ に対して無分岐で成り立ち、Rocq の `lia` で直接決定可能です）。

### 4.1 原子座標ハミルトニアン $\mathcal{H}_{\mathrm{coord}}(h) = 0$

$h = (s, a, i, \mathit{off})$ に対し、次の5項和を定義します。

$$\begin{aligned}
\mathcal{H}_{\mathrm{coord}}(s, a, i, \mathit{off}) \;:=\;& \big(s(s-1)(s-2)\big)^2 + \big(s(s-1)(a-3)(a-4)\big)^2 + \big((s-2)a(a-1)(a-2)\big)^2 \\
&+ \big((a-1)(a-3)\,\mathrm{pos}(-i)\big)^2 + \big(s(s-1)\,\mathit{off}\big)^2
\end{aligned}$$

**定理 4.1**：$\mathcal{H}_{\mathrm{coord}}(h) = 0$ が成り立つ必要十分条件は、$h$ が第2.2節の8族の標準座標のいずれかに厳密一致することである。

### 4.2 Birkhoff の5モード下方閉シール束とセル・ハミルトニアン $\mathcal{H}_{\mathrm{cell}}(c) = 0$

4層環境 $(\Gamma_{\mathrm{stg}} \mid \Sigma \mid \Gamma_{\mathrm{tm}} \mid \Delta)$ において、$\Sigma$（ステージ区間）と $\Gamma_{\mathrm{tm}}$（局所閉で導入される自由項型）は互いに依存しないため、軸間の環境依存順序は4元ダイヤモンド半順序 **$1 \prec \{2, 3\} \prec 4$** をなします。この半順序の下方閉部分集合に対応するマスク $(k_1, k_2, k_3, k_4) \in \{0, 1\}^4$ は、4本の2次等式

$$k_2(1 - k_1) = 0, \quad k_3(1 - k_1) = 0, \quad k_4(1 - k_2) = 0, \quad k_4(1 - k_3) = 0$$

のみで完全に特徴づけられます。$K := k_1 k_2 k_3 k_4 = 0$（真のシール；上記4式から自動的に $k_4 = 0$ が導出される）を満たす解は以下の**5モード分配束**に一致します。

| シールマスク $(k_1, k_2, k_3, k_4)$ | 許容される変数軸 | $O(1)$ スキップされる演算 | 役割 |
| :---: | --- | --- | --- |
| **$(0, 0, 0, 0)$** | なし（定数のみ） | 全4軸すべての引き上げ・シフト・代入 | 完全大域閉コンビネータシール（旧 `STotal`） |
| **$(1, 0, 0, 0)$** | $\Gamma_{\mathrm{stg}}$ のみ | $\Sigma, \Gamma_{\mathrm{tm}}, \Delta$ の全演算 | 外側ステージ多相閉型・閉項シール |
| **$(1, 1, 0, 0)$** | $\Gamma_{\mathrm{stg}}, \Sigma$ | **全項演算（`lift 4`, `sub 4`, `subst_free 3`）** | **多相テンプレートシール**（自由・局所ステージ具体化をバリア破壊ゼロで透過） |
| **$(1, 0, 1, 0)$** | $\Gamma_{\mathrm{stg}}, \Gamma_{\mathrm{tm}}$ | **全ローカル演算（`lift 2/4`, `sub 2/4`）** | Locally Closed シール（旧 `SLocal`） |
| **$(1, 1, 1, 0)$** | $\Gamma_{\mathrm{stg}}, \Sigma, \Gamma_{\mathrm{tm}}$ | 高頻度の項 $(\beta)$ 簡約（`lift 4`, `sub 4`） | 項局所閉シール |

セル $c = (r;\; k_1, k_2, k_3, k_4;\; d_s, d_t;\; L;\; \mathit{args})$ に対し、$A := |\mathit{args}|$、$K := k_1 k_2 k_3 k_4$、$S := d_s^2 + d_t^2$、$Q := d_s + d_t$ とおいてセル・ハミルトニアンを以下で定めます。

$$\begin{aligned}
\mathcal{H}_{\mathrm{cell}}(c) \;:=\;& \sum_{j=1}^4 \big(k_j(k_j - 1)\big)^2 + \big(L(L - 1)\big)^2 \\
&+ \big(k_2(1 - k_1)\big)^2 + \big(k_3(1 - k_1)\big)^2 + \big(k_4(1 - k_2)\big)^2 + \big(k_4(1 - k_3)\big)^2 \\
&+ (S - K)^2 + \big((r - 1)(r - 2)\big)^2 + \big((1 - Q)(r - 1)\big)^2 + \big(L(d_s - 1)\big)^2 \\
&+ \big((1 - S)A\big)^2 + \big(S(1 \stackrel{.}{-} A)\big)^2 + \big(S(d_s - 1)(A - 1)\big)^2
\end{aligned}$$

**定理 4.2**：$\mathcal{H}_{\mathrm{cell}}(c) = 0$ が成り立つ必要十分条件は、$c$ が第3.2節の5種の標準基底セル（シールについては上記5モードのいずれか）に厳密一致することである。特に $(S - K)^2 = 0$ により「変位ゼロ $(d_s, d_t) = (0,0) \iff$ シール $K = 0$」および「単位変位 $S = 1 \iff$ 全透過マスク $\vec{k} = (1,1,1,1)$」が単一の2乗項で強制される。

### 4.3 全木スコープ・ハミルトニアン $\mathcal{H}_{\mathrm{scoped}}(\sigma, l_1, m, l_3, n, t) = 0$

期待ソートモード $\sigma \in \{0, 1\}$（$0$: 項・型、$1$: ステージ）、自由軸許可フラグ $l_1, l_3 \in \{0, 1\}$、局所スコープ上限 $(m, n) \in \mathbb{N}_{\mathrm{stg}} \times \mathbb{N}_{\mathrm{tm}}$ のもとで、境界ペナルティ $\mathcal{H}_{\mathrm{bound}}$ と全木ハミルトニアン $\mathcal{H}_{\mathrm{scoped}}$ を以下で定義します。

$$\mathcal{H}_{\mathrm{bound}}(l_1, m, l_3, n, h) \;:=\; \chi_{=1}(a)(1 \stackrel{.}{-} l_1) + \chi_{=2}(a)\big((\mathrm{pos}(i) + 1) \stackrel{.}{-} m\big) + \chi_{=3}(a)(1 \stackrel{.}{-} l_3) + \chi_{=4}(a)\big((\mathrm{pos}(i) + 1) \stackrel{.}{-} n\big)$$

- **葉（空セル列 `Node [] hd`）の基底エネルギー**：
  $$\mathcal{H}_{\mathrm{leaf}}(\sigma, l_1, m, l_3, n, \mathit{hd}) \;:=\; (\sigma \stackrel{.}{-} 1) + \mathcal{H}_{\mathrm{coord}}(\mathit{hd}) + \mathcal{H}_{\mathrm{bound}}(l_1, m, l_3, n, \mathit{hd}) + (1 \stackrel{.}{-} \sigma)(1 \stackrel{.}{-} s_{\mathit{hd}}) + \sigma \cdot s_{\mathit{hd}}$$
  （$\sigma = 0$ のとき $s_{\mathit{hd}} \in \{1, 2\}$〔宇宙ヘッドまたは項変数〕を強制し、$\sigma = 1$ のとき $s_{\mathit{hd}} = 0$〔ステージ原子〕を強制します。）
- **セル列 `Node (c :: rest) hd` の再帰伝播**：
  副次枝のソートモードは単項式 **$\sigma_{\mathrm{arg}}(c) := \mathrm{pos}(d_s^2) \in \{0, 1\}$** のみで一意に決まり（`cell_stage`, `cell_estage` で $1$、`cell_decl`, `cell_earg` で $0$）、後続テープへのスコープはアフィン変換
  $$(l'_1,\; m',\; l'_3,\; n') \;:=\; \big(k_1 l_1,\;\; k_2 m + \mathrm{pos}(d_s),\;\; k_3 l_3,\;\; k_4 n + \mathrm{pos}(d_t)\big)$$
  で更新されます。先頭にステージ0セル条件 $\sigma \cdot |\mathit{cells}|$ を加えることで、ステージ位置に非空セル列が入るキメラも排除されます。

（なお構成的側では、`theories/CoreSpec.v` の `synthesize_coord` および `synthesize_cell` が任意の生数値タプルから基底多様体 $\mathcal{H}_{\mathrm{coord}} = 0$・$\mathcal{H}_{\mathrm{cell}} = 0$ へのベキ等レトラクションを与えます。）

---

## 5. 4軸統一スコープ代数と非連鎖双極子並列簡約

### 5.1 無分岐座標接合 `splice_coord` と2次元引き上げ単一 `sub`

各軸 $\mathrm{ax} \in \{1, 2, 3, 4\}$ に対し、セル $c$ の維持マスク $k_{\mathrm{ax}} \in \{0, 1\}$ と ReLU 局所束縛増分 $\delta_{\mathrm{ax}} := \mathrm{pos}(\mathrm{disp}_{\mathrm{ax}}(c))$（$\mathrm{ax}=2$ で $\mathrm{pos}(d_s)$、$\mathrm{ax}=4$ で $\mathrm{pos}(d_t)$、$\mathrm{ax} \in \{1,3\}$ で $0$）が半直積モノイド $\{0, 1\} \ltimes \mathbb{N}$ の作用を定めます。

1. **局所引き上げ `lift ax amount cutoff t`（$\mathrm{ax} \in \{2, 4\}$）と逆引き上げ `unlift ax cutoff t`**：
   各セルの `args` を現在閾値で変換後、$k_{\mathrm{ax}} = 0$ なら後続テープを一切走査せず **$O(1)$ でそのまま返却**し、$k_{\mathrm{ax}} = 1$ なら閾値を $+\delta_{\mathrm{ax}}$ 進めます。特に $\mathrm{ax} = 2$ では、`head` の `co_axis = 2` を見るだけでステージ原子（$s=0$）と宇宙ヘッド $\mathcal{U}(\mathsf{bv}_{\mathrm{stg}}(j)^{+k})$（$s=1$）の双方を同時にシフトします。
2. **無分岐の葉座標接合 `splice_coord`**：
   対象葉 `hd = (s_h, a_h, i_h, off_h)` に代入項 `Node cs_p hd_p`（`hd_p = (s_p, a_p, i_p, off_p)`）を接合する際、新しい葉座標を単一の無分岐算術式で計算します：
   $$\mathrm{splice\_coord}(\mathit{hd}, \mathit{hd}_p) \;:=\; \big(s_p + (2 \stackrel{.}{-} s_h)s_h,\;\; a_p,\;\; i_p,\;\; \mathit{off}_p + \mathit{off}_h\big)$$
   この1式だけで、① ステージ引数へのステージ代入 $(0,0)\mapsto 0$（オフセット加算）、② 宇宙ヘッド $\mathcal{U}(\alpha^{+k})$ へのステージ代入 $(1,0)\mapsto 1$（宇宙ソート保持＋オフセット加算）、③ 項変数への宇宙代入 $(2,1)\mapsto 1$、④ 項変数への一般項代入 $(2,2)\mapsto 2$ の全4ケースが一様に処理されます。
3. **異軸捕獲ゼロの2次元引き上げ局所代入 `sub ax p cutoff t`（$\mathrm{ax} \in \{2, 4\}$）**：
   初期深さベクトル $(\Delta_2, \Delta_4) := (\chi_{=2}(\mathrm{ax})\cdot\mathit{cutoff},\ \chi_{=4}(\mathrm{ax})\cdot\mathit{cutoff})$ から開始し、$k_{\mathrm{ax}} = 0$ のシールでは後続テープを **$O(1)$ スキップ**し、$k_{\mathrm{ax}} = 1$ のセルを通過するたびに
   $$(\Delta'_2,\; \Delta'_4) \;:=\; \big(k_2 \Delta_2 + \mathrm{pos}(d_s),\;\; k_4 \Delta_4 + \mathrm{pos}(d_t)\big)$$
   と両局所軸の深さを同時追跡します。対象葉（$a_h = \mathrm{ax} \land i_h = \Delta_{\mathrm{ax}}$）に到達した際、
   $$p' \;:=\; \mathrm{lift}\ 2\ \Delta_2\ 0\ (\mathrm{lift}\ 4\ \Delta_4\ 0\ p) \;=\; \mathrm{Node}\ \mathit{cs}_{p'}\ \mathit{hd}_{p'}$$
   をテープ末尾へリスト連接し、`splice_coord hd hd_{p'}` を新ヘッドとします。これにより、項代入 `sub 4` がステージ束縛 `cell_stage` を潜った際にも実引数 $P$ 内の局所ステージ変数が正確に $+\Delta_2$ 引き上げられ、異軸変数捕獲が完全に防止されます。
4. **シフト完全ゼロの自由パラメータ並列代入 `subst_free ax rho t`（$\mathrm{ax} \in \{1, 3\}$）**：
   各像 $\rho(x)$ は $(m, n) = (0, 0)$（局所閉）を満たすため深さ追跡も引き上げも一切行わず、$k_{\mathrm{ax}} = 0$ のシールを $O(1)$ でスキップし、`co_axis hd = ax` の葉に $\rho(x)$ を `splice_coord` で直接連接します。

### 5.2 非連鎖双極子対消滅と並列開発（`pstep` / `compl` / `op_step`）

負電荷セル $c_-$（$r = 1 \land d_s + d_t = -1$、作用軸 $\mathrm{ax} = 2 \text{ if } d_s = -1 \text{ else } 4$、引数 $[p]$）と後続テープ $m$ に対し、先頭の透過シール列を読み飛ばして対応する正電荷 $\lambda/\Lambda$ セル（$r = 1 \land \mathrm{disp}_{\mathrm{ax}}(c_+) = +1$）の本体を取り出す関数を `peel_pos ax m : option tm` とします。

- **4規則並列簡約 `pstep`**（`theories/CoreSpec.v` 第5節）：
  1. `ps_head`：整形式座標葉 `Node [] hd` の反射簡約。
  2. `ps_cell`：任意セル $c$ のヘッダ保持・副次枝と後続テープの並列合同簡約（シールの場合は内部境界条件 `cell_subsort_ok` を保持）。
  3. `ps_seal_out`：整形式シールセル $c$ の透過アンラップ簡約 `prepend_cell c m => m'`。
  4. `ps_beta`：元のテープで `peel_pos ax m <> None` が成り立ち、並列簡約後 `peel_pos ax m' = Some b'` かつ `p => p'` のとき、`prepend_cell c_- m => sub ax p' 0 b'`。
- **極大並列開発 `compl` と実行時評価器 `op_step`**：
  `compl` は全シールをアンラップしつつ、**元の未簡約後続テープ `orig_m` で `peel_pos ax orig_m <> None` であった隣接双極子のみ**を `sub ax (compl p) 0 body'` で1回縮約します（`sub` で新たに生じた双極子を同一パス内で連鎖消滅させないため、Rocq の構造的再帰のみで15行で停止し、Tait–Martin-Löf の三角性質 `pstep t u -> pstep u (compl t)` と Church–Rosser 合流性が成立します）。`op_step` はシールを温存し、関数と実引数が同一マスクのシールを持つ場合にシール内部で代入して同じシールを再装着する定数畳み込みを実行します。

---

## 6. 純粋 $\omega^2$ 両側区間順序・4層環境とコア型体系

### 6.1 `Typing` から完全分離された純粋ステージ文脈 `WfStageCtx` と共通極限上界

ステージ環境 $(\Gamma_{\mathrm{stg}} \mid \Sigma)$（状態 $(i_s, m)$）は項や計算簡約を一切含まず、`ord_w2`（$\omega \cdot t + k$、$t, k \in \mathbb{N}$ の辞書式順序）上の妥当評価 `ValidStageVal` のみによって独立に定義されます。

- 区間宣言 $d = (\mathit{lim}, U, [s_1, \dots, s_k])$ に対する評価条件 `sat_decl` は、（$\mathit{lim} = 1$ ならば評価値が極限順序数 $\omega \cdot t\ (t \ge 1)$ であること）、すべての下界について $\llbracket s_r \rrbracket < \alpha$、および上界について $\alpha < \llbracket U \rrbracket$ が成り立つことです。
- 環境拡張 `wsc_fstg`・`wsc_lstg` および `cell_stage` 形成には **区間非空性 `Inhabited`**（すべての妥当評価 $(F, B)$ に対し条件を満たす $\alpha \in \mathrm{Ord}_{\omega^2}$ が存在すること）を課します。これにより任意の開ステージ文脈に少なくとも1つの妥当評価が存在することが帰納的に保証され、**開文脈での非反射律 $\neg(\Gamma_{\mathrm{stg}} \mid \Sigma \vdash s < s)$**（したがって `no_self_universe` $\neg(\mathcal{U}(s) : \mathcal{U}(s))$）が成立します。
- さらに天井 $\top$ を廃したことで、任意の開文脈においてすべての整形式ステージ $s$ がある定数極限 $\underline{\omega \cdot t}$ で上から抑えられる定理 **`stage_upper_bound`**（$\exists t \in \mathbb{N},\ s < \underline{\omega \cdot t}$）と2ステージの共通上界定理 **`stage_common`** が無条件に成立します。

### 6.2 4層環境 $(\Gamma_{\mathrm{stg}} \mid \Sigma \mid \Gamma_{\mathrm{tm}} \mid \Delta)$ と純粋 fibrant 型付け `HasType`（10規則）

変換同値 `Conv`（$\simeq$）上の2規則強累積部分型 `Cumul`（$\preceq$：`cum_conv` と `cum_u`）のもとで、`WfDomAt` や非 fibrant 擬似型を一切持たない純粋な fibrant 型付け判断 $\Gamma_{\mathrm{stg}} \mid \Sigma \mid \Gamma_{\mathrm{tm}} \mid \Delta \vdash_{(i_s, m, i_t, n)} M : T$ が以下の10規則で与えられます（完全な形式定義は `theories/CoreSpec.v` 第7節参照）。

1. **`h_btm`（局所項変数）**：$\mathrm{lookup\_ltm}(\Delta, y) = \mathrm{Some}\ T \implies \mathrm{Node}([], \mathsf{bv}_{\mathrm{tm}}(y)) : T$（軸4のみで $y+1$ 段引き上げ）。
2. **`h_ftm`（自由項パラメータ）**：$x < i_t \land \mathrm{lookup\_ftm}(\Gamma_{\mathrm{tm}}, x) = \mathrm{Some}\ T \implies \mathrm{Node}([], \mathsf{fv}_{\mathrm{tm}}(x)) : T$（**全4軸でシフト完全ゼロ**）。
3. **`h_univ`（強累積 Russell 宇宙形成）**：$\Gamma_{\mathrm{stg}} \mid \Sigma \vdash s_1 < s_2 \implies \mathcal{U}(s_1) : \mathcal{U}(s_2)$。
4. **`h_decl_lam`（項 $\lambda$ 導入）**：$A : \mathcal{U}(s_a) \land (\Delta, A \vdash B : \mathcal{U}(s_b)) \land (\Delta, A \vdash M : B) \implies (\mathsf{decl}_1(A) \triangleright M) : (\mathsf{decl}_2(A) \triangleright B)$。
5. **`h_decl_pi`（項 $\Pi$ 形成）**：$A : \mathcal{U}(s) \land (\Delta, A \vdash B : \mathcal{U}(s)) \implies (\mathsf{decl}_2(A) \triangleright B) : \mathcal{U}(s)$（軸4の拡張はステージ座標 $s$ を一切シフトしないため、コドメイン宇宙も無変換の $\mathcal{U}(s)$ そのままとなる）。
6. **`h_stg_lam`（区間ステージ $\Lambda$ 導入）**：$\mathrm{Inhabited}(\mathit{lim}, U, L)$ のもとで $\Sigma' := (\Sigma, (\mathit{lim}, U, L))$、$\Delta' := \Delta^{\uparrow_2 1}_0$ とおくと、$(\Sigma' \mid \Delta' \vdash B : \mathcal{U}(s_b)) \land (\Sigma' \mid \Delta' \vdash M : B) \implies (\mathsf{stage}_1(\mathit{lim}, U, L) \triangleright M) : (\mathsf{stage}_2(\mathit{lim}, U, L) \triangleright B)$。
7. **`h_stg_pi`（区間ステージ多相 $\Pi$ 形成）**：$\mathrm{Inhabited}(\mathit{lim}, U, L) \land (\Gamma_{\mathrm{stg}} \mid \Sigma \vdash U \le s) \land (\Sigma' \mid \Delta' \vdash B : \mathcal{U}(s^{\uparrow_2 1}_0)) \implies (\mathsf{stage}_2(\mathit{lim}, U, L) \triangleright B) : \mathcal{U}(s)$。
8. **`h_earg`（関数適用）**：$M : (\mathsf{decl}_2(A) \triangleright B) \land P : A \implies (\mathsf{earg}(P) \triangleright M) : \mathrm{sub}_4(P, 0, B)$。
9. **`h_estage`（ステージ具体化適用）**：$M : (\mathsf{stage}_2(\mathit{lim}, U, L) \triangleright B) \land s \in (L \prec_{\mathit{lim}} U) \implies (\mathsf{estage}(s) \triangleright M) : \mathrm{sub}_2(s, 0, B)$。
10. **`h_seal`（Birkhoff 5モードシール導入）と `ty_cumul`（強累積変換）**：
    - $\mathcal{H}_{\mathrm{cell}}(\mathsf{seal}(k_1, k_2, k_3, k_4)) = 0$ のとき、$k_{\mathrm{ax}} = 0$ の軸を空環境へ射影した制限環境 $\mathrm{project\_env}(\vec{k})$（常に自動で `WfCtx` を満たす）上で $T : \mathcal{U}(s)$ かつ $E : T$ ならば、元の環境上で $(\mathsf{seal}(k_1, k_2, k_3, k_4) \triangleright E) : T$。
    - $M : A \land A \preceq B \land B : \mathcal{U}(s) \implies M : B$。

定義的等式 `DefEq` は同値律・並列簡約 `eq_pstep`（$(\beta)$ とシール展開を統合）・累積 `eq_cumul`・各セルの合同規則に加え、**直交する2本の依存 $(\eta)$ 規則**を持ちます：
- **項の依存 $(\eta)$ 規則（`eq_eta_tm`）**：$\mathsf{decl}_1(A) \triangleright \mathsf{earg}(\mathsf{bv}_{\mathrm{tm}}(0)) \triangleright (M^{\uparrow_4 1}_0) = M$。任意のステージ深さ $m$ のもとで、**$n = 0$（項局所閉境界）において $M^{\uparrow_4 1}_0 \equiv M$ と引き上げシフトが自動消滅**します。
- **ステージの依存 $(\eta)$ 規則（`eq_eta_stg`）**：$\mathsf{stage}_1(\mathit{lim}, U, L) \triangleright \mathsf{estage}(\mathsf{bv}_{\mathrm{stg}}(0)) \triangleright (M^{\uparrow_2 1}_0) = M$。任意の項深さ $n$ のもとで、**$m = 0$（ステージ局所閉境界）において $M^{\uparrow_2 1}_0 \equiv M$ と引き上げシフトが自動消滅**します。

また構造的メタ定理（軸2/軸4のリネーミング・代入、軸1/軸3の右端ゼロコスト弱化・並列代入・torsor シフト同変性）はすべてオリジナル `Typing.v` の一般文脈射 `CtxMor` パターンを4層環境に持ち上げるだけで単一の定理 `Typing_mor` から導出でき、さらに軸間同型 `open_stg`/`close_stg` と `open_tm`/`close_tm` も互いのソートに一切干渉せず独立に成立します。

---

## 7. 直積平方16モード前層意味論 $\mathcal{M}_{(\mathbb{D} \times \mathbb{N})^2}$

最後に、外層様相意味論は新しい前層構成を1つも発明することなく、オリジナルの `theories/Modalities.v` で公理ゼロ検証済みの2軸4モード2-圏 $\mathcal{M}_{\mathbb{D} \times \mathbb{N}}$ の**厳密2-圏としての直積平方**

$$\mathcal{M}_{(\mathbb{D}_{\mathrm{stg}} \times \mathbb{N}_{\mathrm{stg}}) \times (\mathbb{D}_{\mathrm{tm}} \times \mathbb{N}_{\mathrm{tm}})} \;\cong\; \mathcal{M}_{\mathbb{D} \times \mathbb{N}} \;\times\; \mathcal{M}_{\mathbb{D} \times \mathbb{N}}$$

（基底前順序 $(\mathbb{D}_{\mathrm{stg}}, \le) \times (\mathbb{N}_{\mathrm{stg}}, \le) \times (\mathbb{D}_{\mathrm{tm}}, \le) \times (\mathbb{N}_{\mathrm{tm}}, \le)$ 上の共変前層トポスと $4 \times 4 = 16$ モード超立方体 $\{0, 1\}^4$）として即座に与えられます。

- **ステージ LN 因子 $\mathcal{M}_{\mathbb{D}_{\mathrm{stg}} \times \mathbb{N}_{\mathrm{stg}}}$**：可逆シフト群 $\mathsf{sh}^{\mathrm{fstg}}_k$、パラメータ閉鎖コモナド $\Box_1$（$k_1 = 0$）、凝集4段随伴 $(\Box_2, \sharp_2)$（$k_2 = 0$）、内部随伴 $\mathsf{next}_2 \dashv \mathsf{fresh}_2$（ステージ $(\eta)$ 規則に対応）。
- **項 LN 因子 $\mathcal{M}_{\mathbb{D}_{\mathrm{tm}} \times \mathbb{N}_{\mathrm{tm}}}$**：可逆シフト群 $\mathsf{sh}^{\mathrm{ftm}}_k$、パラメータ閉鎖コモナド $\Box_3$（$k_3 = 0$）、凝集4段随伴 $(\Box_4, \sharp_4)$（$k_4 = 0$）、内部随伴 $\mathsf{next}_4 \dashv \mathsf{fresh}_4$（項の依存 $(\eta)$ 規則に対応）。

4軸すべてのモダリティは点ごとに完全可換に共存し、16モード超立方体 $\{0, 1\}^4$ の閉鎖コモナドのうち、内層の依存文脈順序 $1 \prec \{2, 3\} \prec 4$ と両立する5つの下方閉コモナド——$\Box_4$ $(1,1,1,0)$、$\Box_2 \circ \Box_4$ $(1,0,1,0)$、$\Box_3 \circ \Box_4$ $(1,1,0,0)$〔多相テンプレートシール〕、$\Box_2 \circ \Box_3 \circ \Box_4$ $(1,0,0,0)$、$\Box_{\mathrm{tot}}$ $(0,0,0,0)$——が、構文上の5モード `cell_seal` と過不足なく1対1に対応する構造となっています。

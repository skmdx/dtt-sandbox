# 01. 旧 `tape_syntax.md` の根本原因分析と再統合アーキテクチャ設計ノート

本ノートでは、旧仕様 `tape_syntax.md`（$\mathbf{V}^{\mathrm{Cell}}_{\mathrm{LN},\Box}$）に見つかった構造的な穴（計7件：前回の6件＋今回新たに検算で発見した異軸代入時の局所ステージ変数捕獲バグ1件）が**なぜ発生したのか**を単一の根本原因へ遡って特定し、対症療法的なパッチ（2変数 `Conv` 条件の追加や動的マスク緩和など）を一切使わずに**より少ない部品で体系全体を再統合する4つの設計原理**をまとめる。

---

## 1. 旧仕様における7つの穴とその根本原因の対応

旧仕様 `tape_syntax.md` の複雑さと不整合は、すべて以下の**4つの非対称な設計妥協**から派生していた。

| 根本原因（旧仕様の非対称性） | 引き起こされた破綻・バグ |
| --- | --- |
| **原因A：局所軸だけステージ／項を分離し、自由軸 $\mathbb{D}$ は1本に混在させた** | 1. **自由軸衝突（Major 5）**：`Coord(1, x, 0)` で自由ステージ変数と自由項変数がビット列として衝突し、`subst_lvl` が $\mathcal{H}_{\mathrm{scoped}} = 0$ を保存しない。<br>2. **シールの文脈破綻と代入バリア突破（Critical 3）**：自由ステージ $\Gamma_{\mathrm{stg}}$ と自由項 $\Gamma_{\mathrm{tm}}$ を単一マスク $k_l$ で一括遮断したため、多相テンプレートシール $(0, 1, 0)$ が依存順序 $\Gamma_{\mathrm{stg}} \prec \Sigma$ に逆行し、`estage(fv beta)` の $(\beta)$ 簡約で $k_l = 0$ バリア内部に自由変数が侵入して Subject Reduction と合流性が崩壊する。 |
| **原因B：$\omega^2$ の外側に天井定数 $\top$ を足しつつ、単一ステージ $\Pi$ 閉包を維持した** | 3. **Type Validity と主語簡約の崩壊（Critical 1）**：$\Sigma = (\alpha_1, \alpha_2 \prec \top)$ のもとで $A : \mathcal{U}(\alpha_1),\ B : \mathcal{U}(\alpha_2)$ に対する $(A \to B)$ を分類する共通宇宙が存在しなくなり、`type_validity` が偽になる。さらに `cell_egen` で局所ステージ $\beta > \alpha_1, \alpha_2$ を生成・回収すると1ステップ簡約後に型付け不能となる。また $U = \top$ の多相型に `ty-cumul` が適用できない。 |
| **原因C：宇宙 $\mathcal{U}(s)$ をセル `cell_univ`（$r=3$）＋ダミー終端 $\star$（$i=-2$）にし、実引数なしの空負セル `egen` / `eterm_gc` を入れた** | 4. **Canonicity の崩壊（Critical 2）**：`egen \|> (\alpha. U(\alpha)) : U(\omega)` や `eterm_gc \|> (\x:Bool. x) : Bool` が空環境で正当に型付けされるにもかかわらず `unlift = None` で永久停止し、閉じた幽霊正規形が発生する。<br>5. **ハミルトニアンの肥大化と多項式バグ（Critical 4）**：$i = -2, -1$ の負定数と $r = 3$ 末尾終端条件のために $\mu_{\mathrm{off}}, \mu_{\mathrm{up}}, \chi_\star$ が必要になり、さらに $\mathcal{H}_{\mathrm{bound}}$ の整数減算 $1 - (a - c)^2$ が $a = 0, 1$ で非ゼロ発火して閉環境で $\mathcal{U}_0$ すら違法化していた。 |
| **原因D：各軸の単一代入 `sub ax` を1軸独立の閾値シフトのみで定義し、1次元テープ簡約のペアリング境界を未固定にした** | 6. **［新規発見］`sub_tm` の局所ステージ変数捕獲バグ**：項 $P$ は局所ステージ変数 $\mathsf{sv}(0)$ を含み得るにもかかわらず、`sub ax_tm P 0` が `cell_stage`（$\delta_{\mathrm{tm}} = 0,\ \delta_{\mathrm{stg}} = +1$）を潜る際に $P$ をステージ軸で $+1$ 引き上げていなかったため、$(\lambda X.\, \Lambda \beta.\, X)\ \mathcal{U}(\alpha_0) \to \Lambda \beta.\, \mathcal{U}(\beta)$ という変数捕獲が起き、異軸2連双極子の合流性も壊れる。<br>7. **連鎖対消滅の罠（Major 6）**：素朴なボトムアップ `fold_right` では1パス内で新たに露出した双極子まで連鎖消滅し、Tait–Martin-Löf の三角性質 `pstep u (compl t)` が不成立になる。 |

---

## 2. 体系全体を見通した4つの統合設計原理（$\mathbf{V}^{\mathrm{Tape}}_{\mathrm{LN},\Box}$）

パッチを積み上げるのではなく、上記の4つの非対称性をすべて取り除くことで、部品数が大幅に減り、かつ7つの穴が**定義から構造的に発生し得なくなる**新体系 $\mathbf{V}^{\mathrm{Tape}}_{\mathrm{LN},\Box} + \mathcal{M}_{(\mathbb{D} \times \mathbb{N})^2}$ へ統合する。

### 原理1：$2 \times 2$ 直交 Locally Nameless 空間 $(\mathbb{D}_{\mathrm{stg}} \times \mathbb{N}_{\mathrm{stg}}) \times (\mathbb{D}_{\mathrm{tm}} \times \mathbb{N}_{\mathrm{tm}})$ と Birkhoff の5モードシール束

変数のスコープ軸を「ステージ vs. 項」×「自由 torsor $\mathbb{D}$ vs. 局所スタック $\mathbb{N}$」の完全対称な4軸に整理する：

- **軸1（$\mathbb{D}_{\mathrm{stg}}$ / 環境 $\Gamma_{\mathrm{stg}}$）**：自由ステージパラメータ（順序付き $\mathbb{Z}$-torsor、上限 $i_s \in \mathbb{D}_{\mathrm{stg}}$）
- **軸2（$\mathbb{N}_{\mathrm{stg}}$ / 環境 $\Sigma$）**：局所ステージ束縛スタック（自然数、深さ $m \in \mathbb{N}_{\mathrm{stg}}$）
- **軸3（$\mathbb{D}_{\mathrm{tm}}$ / 環境 $\Gamma_{\mathrm{tm}}$）**：自由項・型パラメータ（順序付き $\mathbb{Z}$-torsor、上限 $i_t \in \mathbb{D}_{\mathrm{tm}}$）
- **軸4（$\mathbb{N}_{\mathrm{tm}}$ / 環境 $\Delta$）**：局所項・型束縛スタック（自然数、深さ $n \in \mathbb{N}_{\mathrm{tm}}$）

4層環境 $(\Gamma_{\mathrm{stg}} \mid \Sigma \mid \Gamma_{\mathrm{tm}} \mid \Delta)$ の依存関係は、$\Sigma$（ステージ区間のみ）と $\Gamma_{\mathrm{tm}}$（$(m,n)=(0,0)$ で導入される局所閉型のみ）が互いに独立であるため、次の4元ダイヤモンド半順序をなす：

$$\Gamma_{\mathrm{stg}}\ (\text{軸}1) \;\prec\; \{\,\Sigma\ (\text{軸}2),\;\; \Gamma_{\mathrm{tm}}\ (\text{軸}3)\,\} \;\prec\; \Delta\ (\text{軸}4)$$

**Birkhoff 双対性によるシールの完全分類**：
この半順序の下方閉集合（環境射影が常に無条件で `WfCtx` を保ち、かつ許容軸への代入が決して遮断軸の変数を持ち込まない部分空間）は、次の4つの2次等式のみで特徴づけられる：

$$k_2(1 - k_1) = 0, \quad k_3(1 - k_1) = 0, \quad k_4(1 - k_2) = 0, \quad k_4(1 - k_3) = 0 \qquad (k_j \in \{0, 1\})$$

- $K := k_1 k_2 k_3 k_4 = 1$（非シール）の解は $(1, 1, 1, 1)$ のみ。
- $K = 0$（真のシール、自動的に $k_4 = 0$ が導かれる！）の解は**ちょうど以下の5モード分配束**になる：
  1. $(0, 0, 0, 0)$：**完全大域閉シール**（全4軸の走査を $O(1)$ スキップ）
  2. $(1, 0, 0, 0)$：**自由ステージ専用シール**（$\Sigma, \Gamma_{\mathrm{tm}}, \Delta$ を $O(1)$ スキップ）
  3. $(1, 1, 0, 0)$：**多相テンプレートシール**（全項軸 $\Gamma_{\mathrm{tm}}, \Delta$ を $O(1)$ スキップしつつ、自由・局所ステージ具体化をバリア突破ゼロで透過！）
  4. $(1, 0, 1, 0)$：**Locally Closed シール**（両局所軸 $\Sigma, \Delta$ を $O(1)$ スキップ、旧 `SLocal`）
  5. $(1, 1, 1, 0)$：**項局所閉シール**（高頻度の関数 $(\beta)$ 簡約 `sub_tm` / `lift_tm` を $O(1)$ スキップ）

これにより、**動的なマスク書き換えを一切行うことなく多相テンプレートシールが完全に健全化**し、同時に自由軸のソート衝突も消滅し、前層意味論はオリジナル `Modalities.v` の4モード前層圏の直積平方 $\mathcal{M}_{\mathbb{D} \times \mathbb{N}} \times \mathcal{M}_{\mathbb{D} \times \mathbb{N}}$（16モード超立方体）として公理ゼロで即座に得られる。

---

### 原理2：宇宙の葉座標 `Coord` への吸収と $\top$ なし純粋 $\omega^2$ 両側区間束縛

0セルのステージ座標 $s$ を包むためだけに存在していた `cell_univ`（$r = 3$）とダミー終端 $\star$（$i = -2$）、および共通上界補題を破壊していた天井 $\top$（$i = -1$）を撤去し、4フィールド純数値レコード `Coord` に統一する：

$$\mathrm{Coord} \;:=\; \{\; \mathrm{co\_sort} : \mathbb{N},\quad \mathrm{co\_axis} : \mathbb{N},\quad \mathrm{co\_index} : \mathbb{Z},\quad \mathrm{co\_offset} : \mathbb{N} \;\}$$

- `co_sort = 0`（ステージ原子）：`co_axis` $\in \{0, 1, 2\}$。$\underline{\omega \cdot t + \mathit{off}}$、$(\mathsf{fv}_{\mathrm{stg}}(x))^{+\mathit{off}}$、$(\mathsf{bv}_{\mathrm{stg}}(j))^{+\mathit{off}}$。
- `co_sort = 1`（Russell 宇宙ヘッド $\mathcal{U}(s)$）：`co_axis` $\in \{0, 1, 2\}$。ステージ座標 $s$ の `co_sort` を $0 \mapsto 1$ に変えただけの0セル葉 `Node [] (Coord 1 a i off)`！
- `co_sort = 2`（項・型変数ヘッド）：`co_axis` $\in \{3, 4\}$、`co_offset = 0`。$\mathsf{fv}_{\mathrm{tm}}(x)$、$\mathsf{bv}_{\mathrm{tm}}(y)$。

**得られる劇的な単純化**：
1. **負のマジックナンバーの完全消滅**：偶数軸 $a \in \{0, 2, 4\}$ はすべて $i \ge 0$（自然数領域）、奇数軸 $a \in \{1, 3\}$ はすべて $i \in \mathbb{Z}$（$\mathbb{D}$-torsor 領域）という完全な偶奇対称性を持つ。
2. **宇宙終端キメラの構造的消滅**：$\mathcal{U}(s)$ が最初からテープ末尾 `head` に置かれるため、「`cell_univ` の後ろにセルが続くキメラ」や「`r = 3` と `c_star` の双方向一致条件」がデータ構造上表現不能になり、$\Pi$ 平坦化と同様に構文定義から消滅する。
3. **Type Validity と単一レベル $\Pi$ 閉包の完全回復**：すべてのステージ束縛 $(L \prec_{\mathit{lim}} U)$ の上界 $U$ が純粋な $\omega^2$ ステージであるため、オリジナル `v-ln-dtt` の `lvl_upper_bound`（任意の開文脈ですべてのステージが定数極限 $\underline{\omega \cdot t}$ で上から抑えられる性質）と `lvl_common` が両側区間束縛 $(L \prec_{\mathit{lim}} U)$ のもとでも無条件に成立し、`max` 演算子なし・超ソート例外なしで全判断の Type Validity が成立する。

---

### 原理3：$\mathbb{Z}^2$ 十字ポリトープの5基底セルと $S = K$・空負セル撤去

Canonicity を破壊していた実引数なしの空負セル `cell_egen`・`cell_eterm_gc` を撤去する（未使用項束縛の除去は居住証人 $a_0 : A$ を伴う通常の `cell_earg a_0` で停止せず実行でき、上位宇宙の一時利用も $\omega^2$ の有界階層と通常の `cell_estage s_0` で停止せず実行できる）。

すると、全構文の `Cell` は変位ベクトル $(d_s, d_t) \in \mathbb{Z}^2$ の $L^1$ 単位球（5点十字ポリトープ $\{(+1,0), (-1,0), (0,+1), (0,-1), (0,0)\}$）と1対1に対応する**5種の基底セルのみ**となる：

1. `cell_stage`：$(d_s, d_t) = (+1, 0)$、$r \in \{1, 2\}$、$\vec{k} = (1,1,1,1)$、$L \in \{0, 1\}$、`args = U :: L_low`（$|\mathit{args}| \ge 1$）
2. `cell_estage`：$(d_s, d_t) = (-1, 0)$、$r = 1$、$\vec{k} = (1,1,1,1)$、$L = 0$、`args = [s]`（$|\mathit{args}| = 1$）
3. `cell_decl`：$(d_s, d_t) = (0, +1)$、$r \in \{1, 2\}$、$\vec{k} = (1,1,1,1)$、$L = 0$、`args = [A]`（$|\mathit{args}| = 1$）
4. `cell_earg`：$(d_s, d_t) = (0, -1)$、$r = 1$、$\vec{k} = (1,1,1,1)$、$L = 0$、`args = [P]`（$|\mathit{args}| = 1$）
5. `cell_seal`：$(d_s, d_t) = (0, 0)$、$r = 1$、$K = k_1 k_2 k_3 k_4 = 0$、$L = 0$、`args = []`（$|\mathit{args}| = 0$）

すべての妥当セルで **$S := d_s^2 + d_t^2 = K$** が恒等的に成り立ち、副次枝のソートモードも単項式 **$\sigma_{\mathrm{arg}} = d_s^2 \in \{0, 1\}$** のみで一様に決まる。また、すべての双極子対消滅が実引数への全域関数 `sub` となり、`unlift = None` による簡約停止が完全に消滅する。

---

### 原理4：2次元局所引き上げ付き代入と非連鎖2セル窓並列簡約

1. **2次元局所引き上げによる異軸変数捕獲の防止**：
   テープを左から右へ走査して局所代入を行う際、通過したセルの局所束縛増分を **2次元ベクトル $(\Delta_s, \Delta_t) \in \mathbb{N}_{\mathrm{stg}} \times \mathbb{N}_{\mathrm{tm}}$**（各セルで $(\Delta_s + \mathrm{pos}(d_s),\ \Delta_t + \mathrm{pos}(d_t))$）として追跡する。
   - `sub_tm P c t` が対象葉 $\mathsf{bv}_{\mathrm{tm}}(\Delta_t + c)$ に到達したとき、実引数 $P$ に **$\mathrm{lift}_2(\Delta_s, 0)\big(\mathrm{lift}_4(\Delta_t + c, 0)(P)\big)$** を適用してからテープ連接する。これにより `sub_tm` が `cell_stage` を跨いだ際の局所ステージ変数捕獲が完全に解消され、`sub_tm` と `sub_stg` の異軸交換律が厳密に成立する。
   - しかも下方閉シール条件 $k_4 \le k_2$ により、`sub_tm` が進行中（$k_4 = 1$）である限り必ず $k_2 = 1$ が保証されるため、途中でステージ遮断シールと衝突することもない。
2. **元テープ基準の非連鎖双極子並列開発（`pstep` / `compl` / `op_step`）**：
   元の未簡約テープにおいて $c_- :: s_1 :: \dots :: s_q :: c_+ :: \mathit{rest}$（$q \ge 0$、各 $s_j$ はシール、$\mathrm{annihilate}(c_-, c_+)$）をなす隣接双極子のみを1組の赤基として同時消費し、`sub` によって新たに生じた双極子は次ステップへ送る。これによりオリジナル `v-ln-dtt` と同型の Tait–Martin-Löf 三角性質 `pstep t u -> pstep u (compl t)` と Church–Rosser 合流性が無条件に成立する。

# `{Lvl, U, UOmega}` の統合とコンストラクタ最小限界の理論分析 (`04_constructor_minimization.md`)

## 1. 結論の要約

`AxisUnivPolyNoLMax.hs`（全8コンストラクタ：`Atom Axis, Lvl, U, UOmega, A, L, Pi, S`）に残っていた宇宙多相用の3コンストラクタ `{Lvl, U, UOmega}` は、表現力やメタ理論（強正規化・合流性・主部簡約・無矛盾性）を一切損なうことなく **単一の1引数コンストラクタ `U Term` のみへと統合でき、`Term` 全体を全6コンストラクタ（単相2軸コア＋`U` の1個のみ）まで削減できる**。しかも副産物として、宇宙階層は $\omega + k$ から **$\omega^2$（すべての $\mathcal{U}_{\omega \cdot m + l}$）の超限宇宙多相** へと自然に一般化される。

一方で、`U` まで削って **全5コンストラクタ（`Atom Axis, A, L, Pi, S`）に落とすことは不可能** であり、全6コンストラクタが本設計思想における厳密な理論的下限となる。

| 段階 | `Term` のコンストラクタ構成 | 個数 | 統合の仕組み | 到達する宇宙階層 |
|---|---|---|---|---|
| 出発点 | `Atom Axis \| Lvl \| U Term \| UOmega \| A \| L \| Pi \| S` | **8** | `Lvl`, `U`, `UOmega` が独立 | $\mathcal{U}_l$ ($l \lt \omega$) と $\mathcal{U}_{\omega + k}$ |
| 第1段削減 | `Atom Axis \| Lvl \| U Term \| A \| L \| Pi \| S` | **7** | **`UOmega` を反復 `U`（`U (U 0)`）へ統合** | **$\mathcal{U}_{\omega \cdot m + l}$ ($\lt \omega^2$)** |
| **第2段削減（最小限界）** | **`Atom Axis \| U Term \| A \| L \| Pi \| S`** | **6** | **さらに `Lvl` を `Atom Univ`、`0` を `Atom Univ [△]` へ統合** | **$\mathcal{U}_{\omega \cdot m + l}$ ($\lt \omega^2$)** |
| 第3段（不可能） | `Atom Axis \| A \| L \| Pi \| S` | 5 | `U` の消去は Girard のパラドックスまたは主部簡約崩壊を招く | 不可能（定理1・定理2） |

---

## 2. 定理1：なぜ `U` だけは消せないのか（Russell 宇宙とレベル型の分離不可能性）

構文主導の最小型推論と累積的部分型付け（$\Gamma \vdash t : T \iff \Gamma \vdash_{\min} t \Rightarrow T_0 \land T_0 \preceq T$）を持つ体系において、`U` を削除して「レベル項 $\ell : \mathsf{Lvl}$ 自身がそのまま Russell 宇宙である（$\Pi(A : \ell).\ B$ と直接書ける）」と同一視することを考える。

宇宙多相として機能するためには、少なくとも以下の2性質が必要である：
1. **有限宇宙のレベル実体化**：任意の具体的宇宙 $\mathcal{U}_k$ をレベル引数に渡せる（$\vdash \mathcal{U}_k : \mathsf{Lvl}$）。
2. **型としての宇宙階層（Type-in-Type-above）**：任意の具体的宇宙 $\mathcal{U}_k$ を1つ上の宇宙の型引数に渡せる（$\vdash \mathcal{U}_k : \mathcal{U}_{k+1}$）。

このとき $\mathcal{U}_1$ の最小型 $T_{\min}(\mathcal{U}_1)$ は $T_{\min}(\mathcal{U}_1) \preceq \mathsf{Lvl}$ かつ $T_{\min}(\mathcal{U}_1) \preceq \mathcal{U}_2$ を満たさなければならない。
- **ケースA（$\mathsf{Lvl} \preceq \mathcal{U}_m$ となる宇宙 $\mathcal{U}_m$ が存在する場合）**：
  条件1より $\vdash \mathcal{U}_m : \mathsf{Lvl}$ であるため、累積性 $\mathsf{Lvl} \preceq \mathcal{U}_m$ から **$\vdash \mathcal{U}_m : \mathcal{U}_m$ が導出され、Girard のパラドックスにより無矛盾性が崩壊する**。
- **ケースB（$T_{\min}(\mathcal{U}_k) = \mathcal{U}_{k+1} \preceq \mathsf{Lvl}$ とする場合）**：
  宇宙の累積性 $\mathcal{U}_0 \preceq \mathcal{U}_1$ と推移律から **$\mathcal{U}_0 \preceq \mathsf{Lvl}$** が生じる。すると宇宙ではない通常のデータ型 $\mathsf{Nat} : \mathcal{U}_0$ まで $\mathsf{Nat} : \mathsf{Lvl}$ を持ってしまい、$(\lambda(\ell : \mathsf{Lvl}).\ \Pi(A : \ell).\ A)\ \mathsf{Nat}$ が簡約前に型検査を通って $\Pi(A : \mathsf{Nat}).\ A$（非ソート上の束縛）へ簡約されるため、**主部簡約（Subject Reduction）が崩壊する**。
- **ケースC（$T_{\min}(\mathcal{U}_k) = \mathsf{Lvl} \not\preceq \mathcal{U}_{k+1}$ とする場合）**：
  そもそも条件2（$\vdash \mathcal{U}_k : \mathcal{U}_{k+1}$）が導出できなくなり、宇宙を多相関数の型引数に渡すことが不可能になる。

したがって、離散的なレベル添字型 $\mathsf{Lvl}$ から累積的な Russell 宇宙階層への埋め込み境界となる1引数構成子 `U` は本質的に不可欠である。

---

## 3. 第1段削減（8 → 7）：反復 `U` による `UOmega` の完全消去と Cantor 順序数算術

従来の `AxisUnivPolyNoLMax.hs` では、`U` の引数は `l : Lvl` のみに制限されており、ソート `S` に `U` を適用した `U (U 0)` などの構文空間はすべて型エラー（未使用の死んだ構文）になっていた。

ここで `U` の意味を **「レベル $l : \mathsf{Lvl}$ に対しては有限宇宙 $\mathcal{U}_l$ を作り、既存のソート $\mathcal{U}_\alpha$ に対しては左からの $\omega$ 加算 $\mathcal{U}_{\omega + \alpha}$ を作る演算子」** と定義する：

- 1重の `U`（$m = 0$）：$\mathtt{U}\ l = \mathcal{U}_l$ （$0, 1, \dots, \ell, \ell+1 \lt \omega$）
- 2重の `U`（$m = 1$）：$\mathtt{U}\ (\mathtt{U}\ l) = \mathcal{U}_{\omega + l}$ （特に $\mathtt{U}\ (\mathtt{U}\ 0) = \mathcal{U}_\omega$, $\mathtt{U}\ (\mathtt{U}\ 1) = \mathcal{U}_{\omega+1}$, $\mathtt{U}\ (\mathtt{U}\ \ell) = \mathcal{U}_{\omega+\ell}$）
- $(m+1)$ 重の `U`：$\mathtt{U}^{m+1}\ l = \mathcal{U}_{\omega \cdot m + l}$ （すべての $\alpha \lt \omega^2$）

### 順序数算術の結合律としての `UShiftUniv`
既存の簡約規則 `UShiftUniv`：
$$(\mathtt{U}\ x)[\triangle] \;\longrightarrow\; \mathtt{U}\ (x[\triangle])$$
は、`_[△]` を右からの $+1$ 加算（$\alpha \mapsto \alpha + 1$）、ソート上の `U` を左からの $\omega$ 加算（$\alpha \mapsto \omega + \alpha$）と読むと、Cantor 順序数算術の結合律
$$(\omega + \alpha) + 1 \;=\; \omega + (\alpha + 1)$$
そのものになっている。そのため、**簡約規則を1行も追加することなく**、$(\mathtt{U}\ (\mathtt{U}\ 0))[\triangle] \longrightarrow^* \mathtt{U}\ (\mathtt{U}\ (0[\triangle]))$（$\mathcal{U}_\omega[\triangle] \equiv \mathcal{U}_{\omega+1}$）および公理 $\Gamma \vdash S : S[\triangle]$ が全超限階層にわたって自動的に成立する。

また、正規形ソート $\mathtt{U}^{m_1+1}\ l_1$ と $\mathtt{U}^{m_2+1}\ l_2$ の累積順序 $(m_1, l_1) \le_{\mathrm{lex}} (m_2, l_2)$ も、`Int` を一切使わず外側の `U` を同時剥離する4行の `univInnerLeq` で完全に決定できる。

---

## 4. 第2段削減（7 → 6）：`Lvl` の `Atom Univ` への統合と理論的下限

さらに `Lvl` コンストラクタを削除するため、`Univ` 軸の基底元とシフトを以下のように割り当てる：
- **`Atom Univ`** $:=$ $\mathsf{Lvl}$（有限レベル型そのもの。公理 $\vdash \mathtt{Atom\ Univ} : \mathtt{U}\ l_0$）
- **`lZero = S (Atom Univ) (Shift Univ)`** $:=$ $0 : \mathsf{Lvl}$（基底レベル $0 = \mathsf{Lvl}[\triangle]$）
- 具体的レベル $k \in \mathbb{N}$ $:=$ `lZero [△]^k` $= (\mathtt{Atom\ Univ})[\triangle]^{k+1} : \mathsf{Lvl}$
- 中立レベル鎖 $e + k$ $:=$ `e [△]^k` $: \mathsf{Lvl}$

### 正当性の要点
1. **型付けの一貫性と主部簡約**：
   `infer ctx (S t (Shift Univ))` において、まず `tyT <- infer ctx t` を実行して部分項 `t` の整形式性を検査した上で、`conv tyT (Atom Univ) || conv t (Atom Univ)` のとき `Right (Atom Univ)` を返す。
   - $t \equiv \mathtt{Atom\ Univ}$ ならば任意の型付き代入 $\sigma$ に対しても $t[\sigma] \longrightarrow_{\beta\upsilon}^* (\mathtt{Atom\ Univ})[\sigma] \longrightarrow \mathtt{Atom\ Univ}$ が保存され、1ステップ簡約 $t \to t'$ でも合流性から $t' \equiv \mathtt{Atom\ Univ}$ が保存される。
   - 自由変数 $X : \mathcal{U}_0$ 上の `X[△]` は `normalize X = Atom Var /= Atom Univ` であるため正しく拒否される。
2. **レベル半順序の同型性（`(lZero, peelLvl)`）**：
   正規形レベル項において `Atom Univ` 単独は型 $\mathcal{U}_0$ を持つためレベル項としては現れず、具体的レベルは必ず1個以上の `Shift Univ` を持つ `lZero [△]^k` となる。したがって `lZero` 自身の剥離だけを止める3行の `peelLvl` を介すことで、レベル順序 `lvlLeqNorm` と最小上界 `chainMax` は7コンストラクタ版と完全に同型に動作する。
3. **定理2（6コンストラクタ最小限界）**：
   もし `U` まで削って5コンストラクタ `{Atom Axis, A, L, Pi, S}` にすると、構文主導の `A`（`Pi` 型の除去）・`L`・`Pi` と変数 `Atom Var` 以外に残るのは0引数の `Atom Univ` と単項シフト `_[△]` のみとなる。開いたレベル変数 $\ell$（`Atom Var`）から `_[△]` で生成できる正規形は $\ell[\triangle]^k$（すべてレベル項 $\mathsf{Lvl}$）しかなく、定理1で要求される「開いたレベル $\ell$ と区別されたソート $\mathcal{U}_\ell$」を構成する独立な単項構成子が存在しない（`A (Atom Univ) ℓ` で代用しようとしても、`Atom Univ` の最小型がソート $\mathcal{U}_0$ であることと `Pi` 型であることが衝突する）。よって6コンストラクタが最小である。

---

## 5. 集合論的モデルによる無矛盾性証明（Grothendieck 宇宙列）

順序型 $\omega^2$ に並んだ到達不能基数の強増加列 $(\kappa_{m, n})_{(m, n) \in \mathbb{N} \times \mathbb{N}}$（辞書式順序 $(m_1, n_1) \lt_{\mathrm{lex}} (m_2, n_2) \implies \kappa_{m_1, n_1} \lt \kappa_{m_2, n_2}$）をとり、Grothendieck 宇宙 $V_{\kappa_{m, n}}$ を考える：
- $\llbracket \mathtt{Atom\ Univ} \rrbracket = \mathbb{N} \in V_{\kappa_{0, 0}}$、$\llbracket \mathtt{lZero} \rrbracket = 0 \in \mathbb{N}$、レベル上の $\llbracket t[\triangle] \rrbracket_\rho = \llbracket t \rrbracket_\rho + 1 \in \mathbb{N}$。
- ソート $S = \mathtt{U}^{m+1}\ l$ に対し $\mathrm{ord}_\rho(S) = (m, \llbracket l \rrbracket_\rho) \in \omega^2$、$\llbracket S \rrbracket_\rho = V_{\kappa_{m, \llbracket l \rrbracket_\rho}}$ と解釈する。
- $\mathrm{ord}_\rho(S[\triangle]) = (m, \llbracket l \rrbracket_\rho + 1) \gt_{\mathrm{lex}} (m, \llbracket l \rrbracket_\rho)$ より $V_{\kappa_{m, n}} \in V_{\kappa_{m, n+1}}$（宇宙公理の健全性）。
- $\Pi(x : A).\ B$ において $x \in \mathrm{FV}(s_{2n})$（$s_{2n} = \mathtt{U}^{m+1}\ l$）のとき、任意の $a \in \llbracket A \rrbracket_\rho$ に対し $\llbracket l \rrbracket_{\rho, a} \in \mathbb{N}$ より $(m, \llbracket l \rrbracket_{\rho, a}) \lt_{\mathrm{lex}} (m+1, 0) = \mathrm{ord}_\rho(\mathtt{nextLimitSort}\ s_{2n})$ が成り立つため、添字集合と全ファイバーが到達不能宇宙 $V_{\kappa_{\max(\mathrm{ord}(s_1), (m+1, 0))}}$ に属し、依存積も同宇宙に閉じて解釈される。
- 空型 $\Pi(X : \mathcal{U}_0).\ X$ は $\emptyset$ と解釈されるため閉じた証明項を持たず、体系は論理的に無矛盾である。

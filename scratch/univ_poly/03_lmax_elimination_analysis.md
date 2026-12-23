# `LMax`（レベル二項上限 $\sqcup$）除去可能性の理論・実装分析 (`03_lmax_elimination_analysis.md`)

## 1. 結論の要約

**結論：`LMax` は構文・簡約規則から完全に削除可能である。**
ただし、「何を代替とするか（あるいは何も足さずに削るか）」によって表現力とカーネル構造に明確なトレードオフが生じる。

1. **そのまま削除＋ソート半順序の正確な最小上界 $\vee_{\mathcal{S}}$（推奨最小構成：`AxisUnivPolyNoLMax.hs`）**
   - 追加コンストラクタ **ゼロ** で `LMax` を削除可能（`Term` は 9 → 8 コンストラクタ、`upsilonRootStep` は 13 → 11 規則）。
   - **最大の恩恵**：自由単項代数 $(0, (-)^+)$ には非自明な等式が存在しないため、約50行あった半束同値ソルバ（`isLevelCtor`, `lvlLeq`, `lvlEq`, `eqNorm`）が丸ごと消滅し、**同値判定が再び元の CoC と同じ `conv a b = (normalize a == normalize b)` の1行に復帰する**。
   - 累積性（$\mathcal{U}_{l_1} \preceq \mathcal{U}_{l_2}$）と Π型のコドメイン共変性があるため、単一レベル多相版コンビネータはもちろん、**2変数 `kPoly` や 3変数 `sPoly` すら変更なしで $\mathcal{U}_\omega$ 内に型付け可能**であり、具体的レベルや同一変数のシフト列へ実体化した瞬間ちゃんと有限宇宙 $\mathcal{U}_k$ に降りる。
   - **唯一の表現力制限**：上限変数を持たない2つの独立なレベル変数 $\ell_1, \ell_2 : \mathsf{Lvl}$ の下で、$A : \mathcal{U}_{\ell_1}$ と $B : \mathcal{U}_{\ell_2}$ を両方含む複合型（$A \to B$ や $A \times B$）の最小ソートが **有限宇宙ではなく $\mathcal{U}_\omega$ に昇格する**（したがって $A \to B$ 自体を型として使う `f : A -> B` は書けるが、未実体化のまま有限宇宙多相関数 `iPoly ? (A -> B)` の型引数に渡すことはできない）。

2. **主部簡約（Subject Reduction）を守るための決定的な罠と `chainMax`**
   - `LMax` を削る際、「比較不能な2つの有限ソート $\mathcal{U}_{l_1}, \mathcal{U}_{l_2}$ に出会ったら無条件で $\mathcal{U}_\omega$ に落とす」という素朴な実装は **1変数多相でさえ主部簡約を破壊する**。
   - 反例：$\Gamma = (\ell : \mathsf{Lvl})$ における $\mathcal{U}_2$（$= \mathcal{U}_{0[\triangle]^2}$）と $\mathcal{U}_{\ell+1}$（$= \mathcal{U}_{\ell[\triangle]}$）は互いに比較不能（$\ell = 0$ なら $2 > 1$、$\ell = 2$ なら $2 < 3$）だが、**`LMax` なしのソート半順序 $(\mathcal{S}, \preceq)$ の内部に有限の最小上界 $\mathcal{U}_{\ell+2}$（$= \mathcal{U}_{\ell[\triangle]^2}$）を持つ**。
   - $(\lambda(X : \mathcal{U}_{\ell+2}).\ X \to \mathcal{U}_\ell)\ \mathcal{U}_1 : \mathcal{U}_{\ell+2}$ は1ステップ簡約で $\mathcal{U}_1 \to \mathcal{U}_\ell$（ドメイン $\mathcal{U}_2$、コドメイン $\mathcal{U}_{\ell+1}$）になるため、ここで $\mathcal{U}_{\ell+2}$ ではなく $\mathcal{U}_\omega$ を返すと型保存（Subject Reduction）が崩れる。
   - `Int` を使わない8行の `chainMax` により $\mathrm{lub}(\mathcal{U}_{0[\triangle]^j}, \mathcal{U}_{e[\triangle]^k}) = \mathcal{U}_{e[\triangle]^{\max(j,k)}}$ を計算すれば、$(\mathcal{S}, \preceq)$ は完全な上限半束（join-semilattice）となり、単調性・代入保存・主部簡約がすべて厳密に成立する。

3. **独立多変数の小複合型まで有限宇宙に留めたい場合（有界レベル量化 `LvlLeq u`）**
   - `LMax` なしで $\Gamma = (\dots, A : \mathcal{U}_{\ell_1}, B : \mathcal{U}_{\ell_2})$ 内の $A \to B$ を有限宇宙に留めるには、呼び出し側に共通上界 $\ell : \mathsf{Lvl}$ を渡させた上で $\ell_1, \ell_2 : \mathsf{Lvl}_{\le \ell}$（Chan & Licata 2025 / Favonia et al. POPL 2023 流の有界レベル量化）を導入する方法がある。
   - ただし `subType`（およびレベル順序判定）が文脈 `Context` に依存するようになり、構文や検査器は `LMax` を持つ現行体系より複雑になる。

---

## 2. `LMax` なしソート半順序 $(\mathcal{S}, \preceq)$ の上限半束構造の証明

`LMax` を除去した正規形ソート集合 $\mathcal{S}$ は以下の3種類からなる：

$$\mathcal{S} = \{ \mathcal{U}_{0[\triangle]^j} \mid j \in \mathbb{N} \} \;\cup\; \{ \mathcal{U}_{e[\triangle]^k} \mid e \text{ は正規中立項},\ k \in \mathbb{N} \} \;\cup\; \{ \mathcal{U}_\omega[\triangle]^m \mid m \in \mathbb{N} \}$$

順序 $\preceq$（`subTypeNorm`）は以下で与えられる：
1. $\mathcal{U}_{0[\triangle]^j} \preceq \mathcal{U}_{0[\triangle]^k} \iff j \le k$
2. $\mathcal{U}_{0[\triangle]^j} \preceq \mathcal{U}_{e[\triangle]^k} \iff j \le k$
3. $\mathcal{U}_{e_1[\triangle]^j} \preceq \mathcal{U}_{e_2[\triangle]^k} \iff (e_1 = e_2 \land j \le k)$
4. $\mathcal{U}_l \preceq \mathcal{U}_\omega[\triangle]^m$（恒真）
5. $\mathcal{U}_\omega[\triangle]^j \preceq \mathcal{U}_\omega[\triangle]^k \iff j \le k$

**定理（$(\mathcal{S}, \preceq)$ の最小上界の存在と一意性）：**
任意の $s_1, s_2 \in \mathcal{S}$ に対し、$(\mathcal{S}, \preceq)$ における最小上界 $s_1 \vee_{\mathcal{S}} s_2$ が一意に存在する：
- 少なくとも一方が $\mathcal{U}_\omega[\triangle]^m$ のとき：比較可能であり大きい方。
- $\mathcal{U}_{0[\triangle]^j} \vee_{\mathcal{S}} \mathcal{U}_{0[\triangle]^k} = \mathcal{U}_{0[\triangle]^{\max(j,k)}}$。
- $\mathcal{U}_{0[\triangle]^j} \vee_{\mathcal{S}} \mathcal{U}_{e[\triangle]^k} = \mathcal{U}_{e[\triangle]^{\max(j,k)}}$（任意の共通上界 $\mathcal{U}_{e'[\triangle]^r}$ は (3) より $e' = e \land r \ge k$、かつ (2) より $r \ge j$ を満たすため $r \ge \max(j,k)$ と同値）。
- $\mathcal{U}_{e[\triangle]^j} \vee_{\mathcal{S}} \mathcal{U}_{e[\triangle]^k} = \mathcal{U}_{e[\triangle]^{\max(j,k)}}$。
- $e_1 \neq e_2$ のとき $\mathcal{U}_{e_1[\triangle]^j} \vee_{\mathcal{S}} \mathcal{U}_{e_2[\triangle]^k} = \mathcal{U}_\omega$（(1),(3) よりいかなる有限ソートも両者の共通上界になり得ず、超限ソート群の最小元は $\mathcal{U}_\omega$）。

**系（単調性・代入保存・主部簡約）：**
1. $\vee_{\mathcal{S}}$ は半順序の正確な join であるため、$s_1' \preceq s_1 \land s_2' \preceq s_2 \implies s_1' \vee_{\mathcal{S}} s_2' \preceq s_1 \vee_{\mathcal{S}} s_2$ が自動的に従う（Narrowing Lemma の成立）。
2. 任意の型付き代入 $\sigma$ に対して $a \preceq b \implies a[\sigma] \preceq b[\sigma]$ が成り立つため、$(s_1 \vee_{\mathcal{S}} s_2)[\sigma]$ は常に $s_1[\sigma], s_2[\sigma]$ の共通上界となり、最小上界性から
   $$(s_1[\sigma]) \vee_{\mathcal{S}} (s_2[\sigma]) \;\preceq\; (s_1 \vee_{\mathcal{S}} s_2)[\sigma]$$
   がすべての代入 $\sigma$ について成立する（Substitution Lemma および Subject Reduction の成立）。

---

## 3. 3方式の比較一覧

| 観点 | 現行（`LMax` あり） | 方式A：`LMax` 純粋削除＋$\vee_{\mathcal{S}}$ | 方式B：`LMax` 削除＋有界レベル `LvlLeq u` |
|---|---|---|---|
| **`Term` コンストラクタ数** | 9 | **8（追加ゼロ）** | 9 (`LMax` → `LvlLeq`) |
| **`conv`（同値判定）** | 半束ソルバ `eqNorm` が必要 | **`normalize a == normalize b` の1行** | `normalize a == normalize b` の1行 |
| **`subType` の文脈非依存性** | 文脈非依存 (`Term -> Term -> Bool`) | **文脈非依存 (`Term -> Term -> Bool`)** | **文脈依存** (`Context -> Term -> Term -> Bool`) |
| **単一変数多相＋累積性** | ○ | **○** | ○ |
| **多変数 `kPoly`, `sPoly` (: $\mathcal{U}_\omega$) と有限宇宙への実体化** | ○ | **○（そのまま成立）** | ○ |
| **1変数と定数の混在 ($\mathcal{U}_2$ と $\mathcal{U}_{\ell+1}$)** | $\mathcal{U}_{2 \sqcup (\ell+1)}$（精密） | **$\mathcal{U}_{\ell+2}$（有限宇宙に留まる・+1の過大評価のみ）** | $\mathcal{U}_{\ell+2}$ または上界変数 |
| **独立2変数の複合型 ($A:\mathcal{U}_{\ell_1}, B:\mathcal{U}_{\ell_2}$ 上の $A \to B$)** | $\mathcal{U}_{\ell_1 \sqcup \ell_2}$（有限宇宙） | **$\mathcal{U}_\omega$ に昇格**（単一上界 $\ell$ を渡せば有限宇宙 $\mathcal{U}_\ell$ で代替可） | 上界 $\ell_3$ と $\ell_1,\ell_2 : \mathsf{Lvl}_{\le \ell_3}$ で有限宇宙 $\mathcal{U}_{\ell_3}$ |
| **データ構造上のレベル畳み込み (`fold LMax`)** | ○ | ×（単項 $\{0, (-)^+\}$ では2入力上界関数は定義不能） | × |

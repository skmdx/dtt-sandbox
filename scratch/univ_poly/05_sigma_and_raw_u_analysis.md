# `U (Atom Var)`（無意味な生構文）の正体と、強 $\Sigma$ 型追加による変化の分析 (`05_sigma_and_raw_u_analysis.md`)

## 1. `U (Atom Var)` に関する2層の事実と代入閉包トリレンマ

### 1.1 文脈による `U (Atom Var)` の二面性
`AxisUnivPoly6Ctor.hs` では、項変数とレベル変数が単一の `Var` 軸（`v1 = Atom Var`）を共有しているため、`U (Atom Var)` 自体は文脈に応じて次の二面性を持つ：
- **意味を持つ場合**：最内の束縛子がレベル変数 `Π(ℓ : Lvl)` または `λ(ℓ : Lvl)` のとき、`U (Atom Var)` は文字通り **$\mathcal{U}_\ell$**（例：`iPolyType = Pi lvl (Pi (U v1) (Pi v1 v2))` 内の `U v1`）を表す正当なソート項である。
- **全く意味のないゴミ項になる場合**：空文脈 `Empty` や通常の項・型束縛 `λ(x : Nat)`・`λ(A : U 0)` の下では、`U (Atom Var)`（$\mathcal{U}_x$）は意味をなさない。さらに `U :: Term -> Term` が任意の生 `Term` を受け取るため、`U (L ...)`, `U (Pi ...)`, `U (Atom Univ)`（`U Lvl`）といった無意味な AST が構文レベルで作れてしまい、`infer` 実行時まで排除されない（Pure Type Systems 特有の「単一未型付け構文 vs 構文的タイトさ」のトレードオフ）。

### 1.2 代入閉包トリレンマ（なぜ単一スパイン未型付け構文では `U Term` が不可避なのか）
未型付け構文上で以下の3条件を同時に要求すると、論理的必然として `U` の引数は一般の `Term` を許容せざるを得ない：
1. **宇宙多相**：束縛されたレベル変数 $\ell$ を用いて $\mathcal{U}_\ell$ を書ける。
2. **束縛・代入の単一スパイン共有（コピペ排除）**：レベル変数も項変数も同じ `Atom Var` で表し、同じ `Slash :: Term -> Subst` で置換する。
3. **未型付け項上の全域的な $\upsilon$-簡約**：
   $$(\mathtt{U}\ (\mathtt{Atom\ Var}))[u/] \;\xrightarrow{\text{USubst}}\; \mathtt{U}\ ((\mathtt{Atom\ Var})[u/]) \;\xrightarrow{\text{FVar}}\; \mathtt{U}\ u$$

未型付け項 $u :: \mathtt{Term}$ に対してこの簡約結果 $\mathtt{U}\ u$ が同じ AST 内に閉じるためには、`U` の引数型は `Term` でなければならない。逆に、構文レベルで無意味な `U (...)` を完全に禁止するには以下のいずれかを選ぶ必要がある：
- **選択肢A（2ソート分離 AST）**：レベル式 `LExpr`（`0`, レベル専用変数 `LVar`, `+1`）を `Term` から分離し `U :: LExpr -> Term` とする。`U` 内に項が混入することは構文的に不可能になる代償として、レベル用の束縛子（`ULam`, `UPi`, `USigma`）と代入・異軸リフト規則の複製が必要となり、さらに後述の第一級レベル存在型からの射影宇宙 `U (Proj FstS p)` は表現できなくなる。
- **選択肢B（GADT による内在的型付け `Term ctx ty`）**：対象言語の統一規則はそのまま維持し、メタ言語（Haskell / Rocq）の依存型・GADT インデックスによって不正な `U` を静的に禁止する。

---

## 2. 強 $\Sigma$ 型（依存対型）を追加すると何が起きるか

### 2.1 `U (Proj FstS p)` が「実際に意味を持つ不可欠な型」として出現する
第一級レベル型 `Lvl : U 0` を持つ本体系に強 $\Sigma$ 型を追加すると、特別な存在量化構文を一切足すことなく、**全有限宇宙にわたる存在型（宇宙バンドル）** がそのまま記述可能になる：

$$\mathsf{AnyType} \;:=\; \Sigma(\ell : \mathsf{Lvl}).\ \mathcal{U}_\ell \;:\; \mathcal{U}_\omega \qquad\qquad \mathsf{Pointed} \;:=\; \Sigma(\ell : \mathsf{Lvl}).\ \Sigma(A : \mathcal{U}_\ell).\ A \;:\; \mathcal{U}_\omega$$

このとき抽象変数 $p : \mathsf{Pointed}$ に対し：
- 第1射影：`π₁ p : Lvl`
- 第2射影の第1射影：`π₁ (π₂ p) : U (π₁ p)` —— AST 上では **`U (Proj FstS (Atom Var))`**！
- 第2射影の第2射影：`π₂ (π₂ p) : π₁ (π₂ p)`

すなわち、`U` が一般の `Term`（特に射影 `Proj FstS p` のような項エリミネータ）を受け取れる設計であったからこそ、レベル存在型の第2成分の型 `(U 1)[π₁ p /] -> U (π₁ p)` が構文内で閉じ、任意の宇宙レベルの点付き型から値を取り出す多相関数 `extractPoint : Π(p : Pointed). π₁ (π₂ p)`（ソート $\mathcal{U}_\omega$）まで型付け可能になる。

### 2.2 $\Pi$ と $\Sigma$ の規則統合（`Q Quant Term Term`）と変性の非対称性
`data Quant = QPi | QSigma` を導入すると、$\Pi$ と $\Sigma$ は以下を **100% 共有** する：
1. **$\upsilon$-簡約**：`S (Q q tyA tyB) s | isVarSubst s -> Just ("Quant", Q q (S tyA s) (S tyB (Lift s)))`
2. **形成・ソート推論規則**：コドメインの正規ソート $s_{2n}$ に `#1` が自由出現しなければ `sortMax s1n s2'`、自由出現すれば（例：$\Sigma(\ell:\mathsf{Lvl}).\ \mathcal{U}_\ell$）`sortMax s1n (nextLimitSort s2n)`（$\mathcal{U}_\omega$ 等へ昇格し、大きい $\Sigma$ 型が有限宇宙に入る Girard のパラドックスを遮断する）。

**唯一の非対称性は累積的部分型関係 `subTypeNorm` の第1成分の変性に現れる**：
- **`QPi`（ドメイン不変・コドメイン共変）**：`a1 == a2 && subTypeNorm b1 b2`
- **`QSigma`（両成分ともに共変）**：`subTypeNorm a1 a2 && subTypeNorm b1 b2`

### 2.3 主部簡約（Subject Reduction）と狭小化補題（Narrowing）における第1成分共変性の必然性
対構成子を最小型推論と整合する `Pair tyB u v`（コドメイン族 `tyB` のみ注釈し、第1成分の型 `tyU` は `u` から最小推論する形式）としたとき：
- $u \longrightarrow u'$ の簡約によって `u` の最小型が真に縮小する場合がある（例：$u = (\lambda(X:\mathcal{U}_2).\ X)\ \mathcal{U}_0$ の最小型は $\mathcal{U}_2$ だが、簡約後 $u' = \mathcal{U}_0$ の最小型は $\mathcal{U}_1 \prec \mathcal{U}_2$）。
- このとき `Pair tyB u v` の推論型 $\Sigma(x : \mathcal{U}_2).\ B$ から簡約後の推論型 $\Sigma(x : \mathcal{U}_1).\ B$ への主部簡約が成り立つためには、**$\Sigma$ の第1成分共変性（$\mathcal{U}_1 \preceq \mathcal{U}_2 \implies \Sigma(x:\mathcal{U}_1).B \preceq \Sigma(x:\mathcal{U}_2).B$）が不可欠**である。
- さらに `infer` の全規則において、部分項から推論された型は共変位置（`Pi` のコドメイン、`Sigma` の両成分、`sortMax`）にしか現れず、不変位置である `Pi` のドメインには構文上の明示注釈しか入らないため、`Sigma` を両成分共変にしても **狭小化補題（Narrowing Lemma）および主部簡約が体系全体で厳密に保持される**。
- また、`whnf` を計算する `headStep` に **`Proj side p -> (\p' -> Proj side p') <$> headStep p`** を含めることで、射影によって取り出されたソート（`π₁ ⟨U 0, Nat⟩`）や関数（`π₂ p arg`）が頭部簡約で正しく展開される。

### 2.4 `LMax` なし設計と $\Sigma$ 型の相互作用
- 単一上界レベル $\ell$ 上の直積・依存和（`Prod : Π(ℓ:Lvl). U ℓ -> U ℓ -> U ℓ`）や、具体的宇宙と多相宇宙の依存和（例：$\mathsf{Nat} : \mathcal{U}_0$ と $\mathsf{Vec}\ \ell\ A\ n : \mathcal{U}_\ell$ の $\Sigma(n:\mathsf{Nat}).\ \mathsf{Vec}\ \ell\ A\ n : \mathcal{U}_\ell$、あるいは `chainMax` による $\mathcal{U}_2 \times \mathcal{U}_{\ell+1} : \mathcal{U}_{\ell+2}$）はすべて **有限宇宙** に留まる。
- 共通上界を持たない独立な2変数 $\ell_1, \ell_2$ 上の $A \times B$（$A : \mathcal{U}_{\ell_1}, B : \mathcal{U}_{\ell_2}$）のみ、未実体化時点では $\mathcal{U}_\omega$ に昇格する（累積性があるため単一上界 $\ell$ を受け取るシグネチャで書けば常に有限宇宙 $\mathcal{U}_\ell$ 内に収まる）。

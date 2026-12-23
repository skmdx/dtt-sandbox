# 2軸明示的代入による `Int` / `Level` レス累積的宇宙多相 (Design Notes)

## 1. 設計制約と基本思想

本ワークスペースでは、これまでの累積的宇宙体系の設計思想を一切妥協せずに維持したまま、**多変数・高階の累積的宇宙多相（Cumulative Universe Polymorphism）** へと拡張する。

1. **`Int`・自然数型・`Level` 型・`Sort` 型の完全不使用**
   項変数インデックスも宇宙レベルオフセットも、独立した数値型や別 AST（`Level`, `Sort`）を一切定義せず、`Term` と `Subst`（および2値の軸タグ `data Axis = Var | Univ`）のみで表現する。
2. **結合演算子 `Comp` を持たない純粋な $\lambda\upsilon$ 明示的代入**
   `Subst` は `Slash Term | Lift Subst | Shift Axis` の3コンストラクタのみとし、未型付け項の上でも $\upsilon$-簡約が強正規化可能（SN）かつ合流的（CR）であることを保つ。
3. **束縛子・適用・置換・文脈の完全共有（コピペ規則の排除）**
   項変数（$x : A$）と宇宙レベル変数（$\ell : \mathsf{Lvl}$）を単一の De Bruijn スパイン（`Atom Var`, `Shift Var`, `Slash`, `Lift`, `L`, `Pi`, `A`, `Context`）上で統一的に扱う。これにより、`ULam` / `UPi` / `UApp` / `USlash` / `ULift` のような重複規則や異軸間 `Lift` の変数捕獲バグを根絶する。
4. **`Prop` を持たない純粋可述的・累積的階層**
   有限階層 $\mathcal{U}_l$（$l : \mathsf{Lvl}$）と、宇宙多相型を分類する超限階層 $\mathcal{U}_\omega, \mathcal{U}_{\omega+1}, \dots$（`UOmega` + `Shift Univ`）のすべてが単一の宇宙公理 $\Gamma \vdash s : s[\triangle]$ と累積的部分型関係 $\preceq$ に従う。

---

## 2. 設計過程で判明した3つの理論的罠と解決策

### 罠1：宇宙多相下における `(g x)[△] -> (g[△]) (x[△])` の非合流性

前段階（単相の累積的宇宙変位）では、`Shift Univ`（$\triangle$）を `A`, `L`, `Pi` 全体に分配し、自由項変数上で `v[△] -> v` と消去できた。
しかし、第一級のレベル抽象 $\lambda(\ell : \mathsf{Lvl}).\ t$ を持つ体系で自由変数 $g : A \to \mathsf{Lvl}$ に対して `App` 分配 $(g\ x)[\triangle] \to (g[\triangle])\ (x[\triangle])$ と $g[\triangle] \to g$ を同時に許すと、$g := \lambda\_.\ 0$ を代入した際に合流性が崩壊する：

- **先に $\beta$-簡約**：$(((\lambda\_.\ 0)\ x)[\triangle]) \longrightarrow 0[\triangle] = 1$
- **先に $\triangle$ 分配**：$(g\ (x[\triangle]))[(\lambda\_.\ 0)/g] \longrightarrow (\lambda\_.\ 0)\ (x[\triangle]) \longrightarrow 0$

**解決策：**
- `App`, `Lam`, `Pi` の構造分配は文脈軸の代入（`isVarSubst s == True`：`Slash`, `Shift Var`, およびそれらの `Lift`）のみに限定する。
- `Shift Univ`（$\triangle$）は `Univ` 軸の $+1$ シフト演算子として機能させ、$\upsilon$-簡約では
  1. 文脈代入との交換則：$(t[\triangle])[s_{\mathrm{Var}}] \longrightarrow (t[s_{\mathrm{Var}}])[\triangle]$（`_[△]` を単項コンストラクタとみなした自然な分配）
  2. 宇宙への押し込み：$(\mathcal{U}\ l)[\triangle] \longrightarrow \mathcal{U}\ (l[\triangle])$
  3. 上限への分配：$(a \sqcup b)[\triangle] \longrightarrow (a[\triangle]) \sqcup (b[\triangle])$
  の3規則のみを持つ。レベル変数 $\ell$ の $+1$ である `1[△]` は正規形として保持され、$\ell := u$ が代入された瞬間に `(1[△])[u/] -> (1[u/])[△] -> u[△]` となって正確に $u + 1$ へ簡約される。

### 罠2：$\forall(\ell : \mathsf{Lvl}).\ \mathcal{U}_\ell \to \mathcal{U}_\ell$ の分類宇宙と Girard のパラドックス回避

もし $\Pi(\ell : \mathsf{Lvl}).\ \mathcal{U}_\ell \to \mathcal{U}_\ell$ がいずれかの有限宇宙 $\mathcal{U}_k$（あるいは `UOmega` 自身が `Lvl` に属する体系）に入ってしまうと、$\ell := k + 1$ でのインスタンス化により非可述的な自己参照が生じ、Girard / Hurkens のパラドックスが導かれる。

**解決策：**
- `Lvl` の値（`Atom Univ` = $0$, `_[△]`, `LMax`）はすべて **有限レベル（$< \omega$）** のみを表し、$\mathsf{Lvl} : \mathcal{U}_0$ とする。
- 宇宙多相型を分類する超限宇宙の基底 `UOmega`（$\mathcal{U}_\omega$）を導入する。`UOmega` 自身への `Shift Univ` の反復適用 $\mathcal{U}_\omega, \mathcal{U}_\omega[\triangle], \mathcal{U}_\omega[\triangle][\triangle], \dots$ によって Agda 2.6.3+ と同等の超限累積階層 $\mathcal{U}_{\omega + k}$ が得られる（`UOmega` は `Lvl` 型の項ではないため $\ell : \mathsf{Lvl}$ に代入することは型システム上不可能）。
- $\Pi(x : A).\ B$（ただし $A : s_1$, $B : s_2$）のソート推論規則：
  - $s_2$（正規形）に束縛変数 $x$（`Atom Var`）が自由に出現しない場合：$s_2$ を外側の文脈へ強化（strengthen）した $s_2'$ との上限 $\max(s_1, s_2')$。
  - $s_2$ に $x$ が自由に出現する場合（例：$\Pi(\ell : \mathsf{Lvl}).\ \mathcal{U}_\ell$ で $s_2 = \mathcal{U}_{\ell+1}$）：有限レベル全体の上限は $\mathcal{U}_\omega$ であるため、**$\max(s_1, \mathcal{U}_\omega)$** を返す（単に $\mathcal{U}_\omega$ ではなく $s_1$ との上限をとることで、$A = \mathcal{U}_\omega \to \mathsf{Lvl} : \mathcal{U}_{\omega+1}$ のような高階ドメインに対しても $\mathcal{U}_{\omega+1}$ となり $\mathcal{U}_\omega$ の可述性が厳密に保たれる）。

### 罠3：`Int` カウンタを使わないスコープ強化（Strengthening）とレベル半束判定

1. **明示的代入のみによる4行の `strengthenNorm`：**
   通常、束縛変数 `#1` の自由出現判定と外側変数のデクリメント（強化）には束縛子の深さ `c :: Int` を追跡する関数を書く必要がある。
   しかし本体系では、`UOmega` が閉じた定数（$\lambda$ でもレベル式でもなく、新たな $\beta\upsilon$-簡約基を一切作らない）であることを利用し、**明示的代入 `Slash UOmega` と `Shift Var` の往復**だけで `Int` を一切使わずに完全な強化が書ける：
   ```haskell
   strengthenNorm :: Term -> Maybe Term
   strengthenNorm t =
     let t' = normalize (S t (Slash UOmega))
     in if normalize (S t' (Shift Var)) == t then Just t' else Nothing
   ```
   **正当性：** 正規形 `t` 内の深さ $k$ にある外側変数 `#1` の出現（$1[\uparrow]^k$）は、`Slash UOmega` によって `UOmega` に置換され、再弱化 `Shift Var` 後も `UOmega` のまま残る（$1[\uparrow]^k \neq \mathtt{UOmega}$）。一方、より外側の変数 $1[\uparrow]^{k+1+m}$ は `Slash UOmega`（`RVar`）で $1[\uparrow]^{k+m}$ に1段アンシフトされ、再弱化で元の $1[\uparrow]^{k+1+m}$ に戻る。したがって再弱化結果が `t` と構文的に一致することと、外側 `#1` が `t` に自由出現しないことは同値であり、そのとき `t'` は正確に強化された項となる。

2. **`Int` を使わない自由有界上限半束 $(0, (-)^+, \sqcup)$ の完全決定手続き：**
   正規化で $(a \sqcup b)[\triangle] \to a[\triangle] \sqcup b[\triangle]$ が分配済みであるため、任意の正規レベル項は原子鎖（$0[\triangle]^k$ または中立項 $e[\triangle]^k$）の有限上限となる。
   $\mathbb{N}$ 上の自由 $(0, (-)^+, \sqcup)$-代数において任意の原子鎖 $A$ は **join-prime**（$A \le B_1 \sqcup B_2 \iff A \le B_1 \lor A \le B_2$）であるため、半束順序 `lvlLeq` は `Int` を一切用いず構造帰納法のみで健全かつ完全に決定できる。

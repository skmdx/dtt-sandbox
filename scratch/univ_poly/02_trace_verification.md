# 手動トレース検証・境界ケース監査ログ (`02_trace_verification.md`)

## 1. クリティカルペア（合流性）の検証完了リスト

`upsilonRootStep` における全重複パターンの合流性を検証済み：

1. **`S (S (U l) (Shift Univ)) s` (`isVarSubst s`)**
   - 外側 `UShiftComm` 先行：`((U l)[△])[s] -> ((U l)[s])[△] -> (U (l[s]))[△] -> U ((l[s])[△])`
   - 内側 `UShiftUniv` 先行：`((U l)[△])[s] -> (U (l[△]))[s] -> U ((l[△])[s]) -> U ((l[s])[△])`
   - 共通正規形：`U ((l[s])[△])`

2. **`S (S (LMax a b) (Shift Univ)) s` (`isVarSubst s`)**
   - 外側 `UShiftComm` 先行：`((a ⊔ b)[△])[s] -> ((a ⊔ b)[s])[△] -> (a[s] ⊔ b[s])[△] -> (a[s])[△] ⊔ (b[s])[△]`
   - 内側 `LMaxUShift` 先行：`((a ⊔ b)[△])[s] -> (a[△] ⊔ b[△])[s] -> (a[△])[s] ⊔ (b[△])[s] -> (a[s])[△] ⊔ (b[s])[△]`
   - 共通正規形：`(a[s])[△] ⊔ (b[s])[△]`

3. **`S (S (S a (Shift Univ)) (Shift Var)) (Slash u)`**
   - 外側 `RVar` 先行：`((a[△])[↑])[u/] -> a[△]`
   - 内側 `UShiftComm` 先行：`((a[△])[↑])[u/] -> ((a[↑])[△])[u/] -> ((a[↑])[u/])[△] -> a[△]`
   - 共通正規形：`a[△]`

4. **`S (S (S a (Shift Univ)) (Shift Var)) (Lift s)`**
   - 外側 `RVarLift` 先行：`((a[△])[↑])[⇑s] -> ((a[△])[s])[↑] -> ((a[s])[△])[↑] -> ((a[s])[↑])[△]`
   - 内側 `UShiftComm` 先行：`((a[△])[↑])[⇑s] -> ((a[↑])[△])[⇑s] -> ((a[↑])[⇑s])[△] -> ((a[s])[↑])[△]`
   - 共通正規形：`((a[s])[↑])[△]`

---

## 2. テストケース監査で検出・修正した2点

コミット `027a55b` の全テスト式を手動型推論トレースした結果、テスト式側の2箇所のレベル・型引数のズレを検出し本コミットで修正した：

1. **`polySelfAppTest` の累積適用テスト**：
   - 修正前：`A (A (A iPoly l2) type2) type0`（`type2` の最小型は `type3` であるため、`iPoly l2` の型引数 `A : U 2` に対して `U 3 ≼ U 2` が不成立となる）。
   - 修正後：`A (A (A iPoly l3) type2) type0`（`iPoly l3` に型引数 `type2 : type3` を渡して関数型 `type2 -> type2` を得た上で、最小型 `type1` を持つ値引数 `type0` を累積性 `type1 ≼ type2` により直接適用）。
2. **`paradoxRejectionTest` の高階ドメイン昇格テスト**：
   - 修正前：`Pi (arr omega0 Lvl) (U (A v1 iPoly))`（`v1 : Uω -> Lvl` の引数には型 `Uω` を持つ型項 `iPolyType` を渡すべきところ、型 `iPolyType` を持つ値項 `iPoly` を渡していた）。
   - 修正後：`Pi (arr omega0 Lvl) (U (A v1 iPolyType))`（`iPolyType : Uω` により `A v1 iPolyType : Lvl` が成立し、`strengthenNorm` が `Nothing` を返して `sortMax omega1 UOmega = omega1` へ正確に昇格・`omega0` で拒否されることを確認）。

## 3. 停止性（相互再帰 `atomLeq` / `lvlLeq` / `eqNorm`）の不変条件確認

- `lvlLeq` は `LMax` ノード数を厳密に減少させて `atomLeq` に到達する。
- `atomLeq` の `otherwise` 節に到達した時点で、両辺 `a, b` は `isOmegaSort == False`・`LMax` でない・`Atom Univ` でない・`S _ (Shift Univ)` でないことが保証される。
- したがって `isLevelCtor a == False` かつ `isLevelCtor b == False` が必ず成り立ち、`eqNorm a b` の呼び出しは `lvlEq` へ再突入せず必ず構文的部分項へと厳密にサイズを減少させる。

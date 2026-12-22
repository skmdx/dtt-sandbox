# 04. Issue #1（`lift` のカットオフ更新漏れ）の修正と一般メタ理論（スコープ保存・置換補題・合流性）の機械化設計

対象 Issue: [skmdx/gemini-sandbox#1](https://github.com/skmdx/gemini-sandbox/issues/1)

---

## 1. バグの原因と生の座標境界における追加監査

### 1.1 直接の原因（`CoreSpec.v` `lift` 内のシャドウイング漏れ）

リビジョン `d777c2a` の `theories/CoreSpec.v` における `lift (ax amount cutoff : nat) (t : tm)` では、セル列走査関数 `go_cells (c : nat)` が正電荷セルを通過するたびに局所カットオフ `c` を `c + cell_delta ax cell` へ更新していたにもかかわらず、`cs = []`（葉 `hd`）の到達判定で更新後の `c` ではなく外側引数 `cutoff` を参照していた：

```coq
(* Buggy (d777c2a): *)
if andb (Nat.eqb (co_axis hd) ax) (Nat.leb cutoff (Z.to_nat (co_index hd)))
```

このため、`cutoff = 0` で閉項 $P = \lambda(w : A).\, w$（`cell_decl 1 A |> tm_btm 0`）を `lift 4 1 0 P` で引き上げると、束縛子 `cell_decl 1 A` の下で `c = 1` に増えているにもかかわらず `0 <= 0` と判定されて `tm_btm 0` が `tm_btm 1` に書き換わり、外側の束縛子への変数捕獲を引き起こしていた。これに伴い、空文脈で正当に型付け可能な閉項

$$S \;:=\; \big((\lambda(f : A \to A).\, (\lambda(y : \mathcal{U}_2).\, f)\ \mathcal{U}_1)\ (\lambda(w : \mathcal{U}_1).\, w)\big)\ \mathcal{U}_0 \;:\; \mathcal{U}_1$$

が内側先行簡約では $\mathcal{U}_0$、外側先行簡約では $\mathcal{U}_1$ という異なる正規形へ分岐し、`Conv` と `ty_cumul` を介して $\mathcal{U}_0 : \mathcal{U}_0$ を許す宇宙階層崩壊に至っていた。

### 1.2 追加監査：`Z.to_nat` クランプの排除と `sub_at` / `splice_tm` の公開

一般の置換補題と合流性を `Admitted` ゼロで機械化するにあたり、`lift`・`unlift`・`sub` の境界挙動を合わせて監査し、以下の3点を整備する：

1. **負の `co_index` に対する `Z.to_nat` クランプの排除**：
   整形式座標（$\mathcal{H}_{\mathrm{coord}}(h) = 0$）では偶数軸 $\{0, 2, 4\}$ 上で常に $\mathrm{co\_index}(h) \ge 0$ が成り立つため `Nat.leb c (Z.to_nat i)` と `Z.leb (Z.of_nat c) i` は完全に同値である。しかし未検証の生構文 `tm` 上では、`i < 0` のとき `Z.to_nat i = 0` にクランプされるため `c = 0` で負のインデックスが誤ってシフト対象になり、生構文上の恒等式 `lift_lift` や `unlift_lift` に毎回 $\mathcal{H}_{\mathrm{coord}} = 0$ の前提が必要になる。
   `lift`（および `lift_coord_stg`）・`unlift`・`sub` の葉比較をすべて整数環 $\mathbb{Z}$ 上の `Z.leb (Z.of_nat c) (co_index hd)` / `Z.ltb` / `Z.eqb` に統一することで、非負領域（全整形式項）での計算結果を 1 ビットも変えずに、`lift_zero`・`unlift_lift`・`lift_lift`・`lift_comm_axes`・`sub_lift_cancel` が**生構文 `tm` 全体で無条件の恒等式**として成立する。
2. **`sub_at` における軸2代入の `e4` 非依存化**：
   `sub_at ax p d2 d4 t` の葉接合における引き上げを
   `let p' := if Nat.eqb ax 2 then lift 2 e2 0 p else lift 2 e2 0 (lift 4 e4 0 p)`
   とする。整形式ステージ `p`（$\sigma = 1$）は軸4の変数を一切含まないため整形式入力での挙動は完全に同一であり、かつ `ax = 2` のときに `e4` への依存が構文的にも消えるため、項遮断シール `(1, 1, 1, 0)`（$k_2 = 1, k_4 = 0$）を跨ぐステージ代入補題が単純化される。
3. **`sub_at` と `splice_tm` のトップレベル公開**：
   `sub` 内部の2次元局所深さ付き補助関数 `sub_at` と葉接合 `splice_tm hd p` をトップレベル定義として公開することで、`c |> m` に対する1セル展開補題 `lift_prepend`・`sub_at_prepend` が `destruct m; cbn; reflexivity` の3行で得られる。

---

## 2. 受理条件に対応する3モジュールの証明構成

単一反例の解消と一般メタ理論の証明を明確に分離し、以下の3ファイルで公理ゼロ・`Admitted` ゼロの Rocq 証明を与える。

### 2.1 `theories/ScopeSub.v`：スコープ保存と引き上げ・代入代数

1. **ハミルトニアン分解と単調性**：
   - `H_cell_zero_inv`（5基底セルと Birkhoff 下方閉条件 $k_4 = 0,\ k_2 \le k_1,\ k_3 \le k_1$ の抽出）
   - `H_scoped_mono`（スコープ上限 $(l_1, m, l_3, n)$ に関する単調性）
   - `H_scoped_prepend`（$\sigma = 0$ における `c |> m` の加法分解）
   - `H_scoped_stage_inv`（$\sigma = 1$ の整形式項が `Node [] hd` かつ `co_sort hd = 0, co_axis hd <= 2` であることの決定）
2. **`lift` / `unlift` の完全代数とスコープ保存**：
   - `lift_zero`, `unlift_lift`, `lift_scoped_id`, `H_scoped_lift`, `wf_raw_lift`
   - `lift_lift`（同軸合成 $c_1 \le c_2 \le c_1 + k_1$）、`lift_lift_comm`（同軸交換 $c_2 \le c_1$）、`lift_comm_axes`（異軸無条件可換 $ax_1 \neq ax_2$）、`lift_splice`
3. **`sub_at` / `sub` のスコープ保存と4通りすべての置換補題**：
   - `sub_at_scoped_id`, `H_scoped_sub_at`, `H_scoped_sub`, `wf_raw_sub`
   - `sub_at_lift_cancel` / `sub_lift_cancel`（弱化消去則）、`sub_var0_lift1`（依存 $\eta$ 消去則）
   - `lift_sub_at_same_ge`, `lift_sub_at_same_le`, `lift_sub_at_cross_2_4`, `lift_sub_at_cross_4_2`（`lift` と `sub_at` の全4象限分配則）
   - `splice_coord_assoc`, `sub_at_splice`, および **`sub_at_sub_zero`**（軸対 $(4,4), (2,2), (4,2), (2,4)$ 全4通りの代入交換補題）

### 2.2 `theories/Confluence.v`：並列簡約のスコープ保存・Tait–Martin-Löf 合流性・単射性

1. **並列簡約の整形式性・スコープ保存と反射性**：
   - `pstep_H_scoped`（全ソート・全スコープでのハミルトニアン零点保存）、`pstep_wf_raw`, `msteps_H_scoped`, `msteps_wf_raw`
   - `pstep_stage_eq`（ステージ項の並列簡約不変性）、`pstep_refl`
2. **引き上げ・代入に関する並列簡約の合同性**：
   - `pstep_lift`（軸2・軸4の `lift` 保存）
   - `pstep_peel_pos`, `peel_pos_sub_none`, `peel_pos_sub_some`
   - **`pstep_sub_at` / `pstep_sub`**（軸2・軸4の並列代入合同補題：`sub_at_sub_zero` を用いて `ps_beta` ケースを閉じる）
3. **極大並列開発 `compl` による三角性質と Church–Rosser 合流性**：
   - `peel_pos_compl`（元のテープで `peel_pos ax m = Some b` ならば `peel_pos ax (compl m) = Some (compl b)`）
   - **`pstep_compl`（Tait–Martin-Löf 三角定理：`pstep t u -> pstep u (compl t)`）**
   - `pstep_diamond`, `msteps_strip`, **`msteps_confluence`（Church–Rosser 合流性）**, `conv_refl`, `conv_sym`, `conv_trans`
4. **宇宙と $\Pi$ の正規形分類・単射性・非交差性**：
   - `msteps_univ_inv`, **`conv_univ_inj`**（$\mathcal{U}(s_1) \simeq \mathcal{U}(s_2) \implies s_1 = s_2$、特に **`~ Conv U_0 U_1`**）
   - `msteps_pi_inv`, **`conv_univ_pi_disjoint`**（$\mathcal{U}(s) \not\simeq (c \triangleright B)$）, **`conv_pi_inj`**（一般正電荷 $\Pi$ セルの単射性）

### 2.3 `theories/Issue1Regression.v`：旧反例の機械化・修正後の収束証明・全軸回帰テスト

1. `Module LegacyBuggyModel`：旧 `buggy_lift` を隔離再現し、`lift_reg_S` が `U_0` と `U_1`（`U_0 <> U_1`）の2つの異なる正規形へ `buggy_msteps` で到達することを機械証明。
2. 修正後 `CoreSpec` での検証：
   - 空文脈での型導出 `HasType (emp_ctx d0 d0) lift_reg_S lift_reg_A`（`S : U_1`）の完全証明
   - 内側先行経路・外側先行経路の双方の `msteps lift_reg_S lift_reg_U0` 証明
   - `Confluence.v` の `conv_univ_inj` から `~ Conv lift_reg_U0 lift_reg_A`（$\mathcal{U}_0 \not\simeq \mathcal{U}_1$）を導出
3. 軸2・軸4双方の束縛子内部／外部／混合スパイン／全5種 Birkhoff シール下での `lift`・`unlift`・`sub` 回帰テスト群。

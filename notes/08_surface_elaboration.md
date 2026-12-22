# 08. 通常の de Bruijn 依存型理論からの elaboration

基準: `54ed2dab22f7f732b25d138d225883b0ff305a5df69dcbc44f5e8d88bfd8fc9d`。
`SurfaceDTT.v` はテープの定義すらインポートしない独立したソース理論。
`SurfaceElaboration.v` は独立代数カーネルへの埋め込み。旧数値核は参照しない。

## 構文と変換

通常の型注釈付き λΠ 計算の構文 `Surface.Expr`:

| ソース | テープ |
|---|---|
| Var i | 局所項参照 BVar i |
| TypeAt n | Universe（Ordinal 0、offset n） |
| Lam A M | 正項セル Lambda（A）、継続 M |
| Pi A B | 正項セル Pi（A）、継続 B |
| App F P | 負項セル Term（P）、継続 F |

de Bruijn index は0始まり。Lam/Pi の型注釈は束縛前、継続は束縛後の文脈で変換する。通常の適用 F P の負セルは F の**前**に置く。文脈は新しい宣言を先頭とし、項局所層へ写す。有限 Russell 宇宙では Π の宇宙は二つのレベルの max。Let は注釈付き λ と適用の糖衣。

## 利用例（Rocq）

```coq
From VTape Require Import SurfaceDTT SurfaceElaboration SurfaceRegression.
Import ListNotations.

(* lambda (A : Type2). lambda (x : A). x *)
Compute (elaborate (Surface.Lam (Surface.TypeAt 2)
  (Surface.Lam (Surface.Var 0) (Surface.Var 0)))).

(* 開いた文脈では最新変数が index 0 *)
Compute (elaborate_program [Surface.TypeAt 1] (Surface.Var 0)).

(* Type2 上の多相恒等関数を Type1、Type0 に適用した項 *)
Check poly_inst_elaborates.
Check poly_inst_native_steps.
```

- `elaborate`: 明示構文をそのままテープへ変換する全関数。
- `elaborate_checked`: 指定深さに対して de Bruijn index が範囲内なら Some を返す。
- `elaborate_program`: 文脈の各宣言をそれより古い文脈で検査し、項のスコープも検査して (Context, tm) を返す。
- `elaborate_certified`: ソースの型導出からカーネルの型導出付きの項を返す。
- `quote`: 通常のソース断片だけを復元する部分関数。ステージ束縛、自由変数、シール、有限宇宙以外のヘッド、不正なセル引数は None で拒否する。

## 保存定理

- `elaborate_scope` と `elaborate_structural`: スコープ判定の一致と構造妥当性。
- `lookup_nth` と `lookup_elaborate`: 文脈参照時の index+1 の引き上げ。
- `elaborate_lift`、`elaborate_sub`: 捕獲回避引き上げ・代入の可換性。二軸対象のうちステージ引き上げはこの断片で恒等。
- `elaborate_parallel`、`elaborate_steps`、`elaborate_conversion`: source の非連鎖並列β、多段階簡約、β変換を保存。
- `elaborate_has_type`: ソースの型導出から独立テープカーネルの型導出。Russell 宇宙の max と累積を含む。
- `elaborate_defeq`: 型付きη・合同・累積を保存。ηを型なしβ変換に入れない。
- `quote_exact`、`elaborate_injective`: 構文の正確な埋め込みと、その像上の逆変換。

`SurfaceRegression.v` は多相恒等関数、その依存積型、Type1/Type0 による具体化、β簡約・型付きη・捕獲回避・不正な index や文脈や追加構文の拒否を検査する。独立 CI でも7ファイルのみで検証する。

明示型・明示宇宙レベルの変換およびソース導出の移送であって、型推論、暗黙引数の挿入、メタ変数の単一化、ソースの一般的な判定可能性・完全性を主張するものではない。

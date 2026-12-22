# 通常の de Bruijn 依存型理論からの elaboration

[SurfaceDTT.v](../theories/SurfaceDTT.v) はセル列によるネイティブ構文と独立した通常の明示型付き λΠ 計算を定義する。[SurfaceElaboration.v](../theories/SurfaceElaboration.v) はネイティブ核への直接の埋め込み。利用者はセル列を直接組み立てずに通常の構文を書ける。

## 構文対応

| ソース `Surface.Expr` | ネイティブ構文 |
| --- | --- |
| `Var i` | `var (BVar i)` |
| `TypeAt n` | `univ (mkStage (Ordinal 0) n)` |
| `Lam A M` | `cell_term Lambda (elaborate A) \|>> elaborate M` |
| `Pi A B` | `cell_term Pi (elaborate A) \|>> elaborate B` |
| `App F P` | `cell_apply Term (elaborate P) \|>> elaborate F` |

de Bruijn index は 0 始まりで、新しい局所宣言を先頭に置く。λとΠの注釈は束縛前の文脈、継続は束縛後の文脈で変換する。適用の負セルは関数の前に置く。ソースは有限 Russell 宇宙を持ち、Πの宇宙レベルは二つのレベルの max。Let は注釈付きλと適用で表せる。

## 実行例

リポジトリをビルドした後、`rocq top -Q theories VTape` で以下を実行できる。

```coq
From Stdlib Require Import List.
From VTape Require Import SurfaceDTT SurfaceElaboration SurfaceRegression.
Import ListNotations.

(* lambda (A : Type2). lambda (x : A). x *)
Compute (elaborate (Surface.Lam (Surface.TypeAt 2)
  (Surface.Lam (Surface.Var 0) (Surface.Var 0)))).

(* 開いた文脈では最新変数が index 0 *)
Compute (elaborate_program [Surface.TypeAt 1] (Surface.Var 0)).

(* 多相恒等関数の具体化と簡約 *)
Check poly_inst_elaborates.
Check poly_inst_native_steps.
```

## API

- `elaborate`: 明示構文をそのままネイティブ構文へ変換する全関数。
- `elaborate_checked`: 指定深さに対して de Bruijn index が範囲内なら `Some`。
- `elaborate_program`: 文脈の宣言と項の**スコープ**を検査して `(Context, tm)` を返す部分関数。
- `elaborate_certified`: ソースの型導出からカーネルの型導出付きの項を返す。
- `quote`: 通常のソース断片だけを復元する部分関数。ステージ束縛、自由参照、シール、有限宇宙以外のヘッド、不正なセルは `None` で拒否する。

`elaborate_program` が成功することと、ソースまたはネイティブの型判断が成立することは別である。

## 保存定理

`elaborate_scope`、`elaborate_structural`、`elaborate_lift`、`elaborate_sub` はスコープ・構造・捕獲回避引き上げ・代入の一致を示す。`elaborate_parallel`、`elaborate_steps`、`elaborate_conversion` はソースのβ簡約と変換を保存し、`elaborate_has_type` および `elaborate_defeq` は累積型付けと型付きη等式を保存する。`quote_exact` と `elaborate_injective` により像上の正確な逆変換・単射性も証明されている。

ソースの一段 β 縮約を真正ネイティブ縮約へ移送し、ネイティブの強正規化を引き戻す。ソースの弱頭 canonicity、宇宙・Πごとの標準形、最下位宇宙の非可住性、任意の整形式文脈における強正規化を証明済み。`SurfaceReductionReflection.v` はネイティブ簡約からソース像への反映を扱い、`SurfaceCanonicityFull.v` は elaboration 後の canonicity も与える。

これは明示型・明示宇宙レベルの埋め込みと導出保存であり、暗黙引数の挿入、メタ変数の単一化、一般の型推論や型検査の全決定可能性を主張するものではない。

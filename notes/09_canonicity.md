# Canonicity：通常の依存型理論と独立テープ核

## 検証済みの定理

通常の明示型付き de Bruijn 依存型理論（有限 Russell 宇宙、
依存 Π、λ、適用、β変換および宇宙累積）について、次の
**弱頭 canonicity** が追加の公理・仮定なしで成立する。

- `surface_canonicity`: `HasType [] M T` ならば、`Steps 0 M N`
  を満たす宇宙・Π・λのいずれかを外形にもつ `N` が存在する。
- `surface_universe_canonicity`: `T = TypeAt i` ならば、到達先は
  宇宙またはΠ。
- `surface_function_canonicity`: `T = Pi A B` ならば、到達先はλ。
- `surface_type0_consistency`: 最下位宇宙 `TypeAt 0` に閉じた
  型付き項は存在しない。
- `elaborated_surface_canonicity` および型別の二つの系:
  ソースで閉じた型付けをもつ項を elaboration したテープは、
  ネイティブ `Steps` によって対応する導入形へ到達する。

ここで主張するのは外側の標準形への到達性であり、すべての副項の
強正規化や、反射的な並列簡約 `Step` の accessibility ではない。
`DefEq` の型付きηとは別に、型判断の β 変換を対象とする。

## 証明の構造

1. `SurfaceReducibility.v`: 厳密に低い有限宇宙層を参照する
   帰納的 `RedTy` と再帰的 `tower`。候補は閉じたスコープ、
   導入形への到達性、逆向き簡約閉性を満たす。Π候補は関数を
   引数候補の元すべてに適用した結果が余域候補に属することを要求する。
2. `SurfaceCoherence.v`: 解釈の層をまたいだ整合性。
   Πの共通還元と閉じた代入の保存を用い、同じ型の候補が点ごとに
   同値であることを示す。
3. `SurfaceInstantiation.v`、`SurfaceInstantiationReduction.v`:
   閉じた同時代入のスコープ・引き上げ・個別代入・lookup・並列簡約・
   変換保存。開いた束縛子の下でもカットオフを明示する。
4. `SurfaceReductionReflection.v`: ソースがスコープ整合なら、
   elaboration 後の任意のネイティブ簡約がソース簡約へ反映され、
   像を外れない。既証明のネイティブ合流性をソースへ戻す。
   閉じた代入の簡約保存もここで証明し、coherence の前提を解消する。
5. `SurfaceFundamental.v`: 型付けの帰納法による fundamental lemma
   （任意の意味的な閉じた代入環境について、型の解釈と項の候補所属が
   存在する）。依存余域の候補族は候補すべての共通部分として選び、
   coherence と点ごとの同値で実現するため選択公理を必要としない。
6. `SurfaceCanonicityFull.v`: 三つの変換代数の前提を実際の定理で
   解消し、閉じた fundamental lemma、型別 canonicity と
   `TypeAt 0` の非可住性を確立する。

## ネイティブ体系全体

ステージ及びシールを含む独立カーネルには、以下を無条件に追加した。

- `native_empty_typing_scope` と `native_typing_scope`:
  項・型が文脈に対して適切にスコープされる。
- `wfctx_stage_val_inhabited`: 整形式文脈には必ず有効なステージ評価が
  存在する（自由ステージの順序、カーソルパディング、局所ステージの
  引き上げを含む）。`native_no_type_in_type` は一般の文脈で成立する。
- `pi_conv_injective` と `pi_cumul_injective`: Πの軸・領域・余域の
  単射性。ステージ領域は同一、項領域および余域はβ変換可能。
- `native_lambda_product_inversion`: 累積型付けを経由したλの型付け
  から、元の領域の妥当性と本体の型付け、Πの成分の変換を取り出す。
- `native_closed_head_progress`: 閉じた型付き項は、対応する標準
  外形の弱頭正規形か、実際にネイティブ `Step` で実現可能な
  弱頭縮約を持つ。
- `head_reduce` と燃料付き `head_eval`: 決定的なβ・シール消去の
  弱頭戦略と健全性。燃料付き評価の成功は、`Steps` と弱頭正規形への
  到達性を保証する。評価の終了とこの戦略の accessibility は同値。
- 回帰例として捕獲回避、シール付き恒等関数、ステージ抽象への
  具体的なステージ引数、および elaboration の多相恒等関数を評価する。

**任意のネイティブ型付き項の正規化は未証明。**
`native_canonicity_from_head_metatheory` は残りの二つの前提
`HeadSubjectReduction` と `ClosedHeadTermination` を明示した
条件付き定理であり、これらの前提を隠したグローバル公理ではない。
一般のステージΠ・シールまでの拡張では、ω² の厳密な順序に沿う
候補層、両軸の意味環境、スコープイデアルによる環境射影、領域を
満たすステージ値への意味的適用を組み込む必要がある。
`op_step` は単独のシールを意図的に保持するため、シールなしの
標準形への到達性は論理簡約 `Steps`（またはシールを消去する
`head_reduce`）について主張する。


## ネイティブ論理関係への拡張（第2段階）

通常の依存型理論の証明を一般化するために、次の補題群も実装した。

- `NativeOrdinalTower.v`：厳密な ω² 順序の整礎性と、二重の自然数
  再帰による層の構成。各層は厳密に下位の序数だけを参照する。
- `NativeReducibility.v`：順序づけられた宇宙、項Π・ステージΠ、
  縮約の逆向き閉性を持つ `NativeRedTy`。ステージΠは有効な引数が
  存在することを要求する。候補の元は閉じており、導入形に到達する。
  項抽象・ステージ抽象の意味的導入、およびシールの導入も証明した。
- `NativeReducibilityTower.v`：具体的な層 `NativeRedTyAt`、
  累積性、最下位層が空であること、宇宙解釈の反転を証明。
- `NativeLocalInstantiation.v`：両局所軸の閉じた代入の成功・スコープ
  保存、ステージ葉の序数評価の正確性、項変数の lookup、閉じた引数に
  よる変換保存と、両軸を順次閉じる代入全体の変換保存。自由変数を
  持つ一般の意味環境や、両軸を混合する
  依存束縛子の下での型付けとの整合性はここでは主張しない。
- `NativeReducibilityTransfer.v`：スコープ保存から候補の Good 性の
  前提を解消、任意の閉じた宇宙項（累積型付けを経由した場合を含む）の
  fundamental lemma の場合を証明し、ステージ抽象とその適用について
  実際の候補所属を証明した。
- `NativeCoherence.v`：任意の序数層にある β 変換可能な型の候補が、
  項ごとに同値であることを証明した。項Πの領域は変換されるが、
  ステージΠの領域の宣言は一致する。余域は閉じた引数による代入の
  変換保存を使う。また閉文脈での意味的累積も証明した。
- `NativeSemanticElimination.v`：候補解釈そのものの簡約・閉じた型への
  変換保存、項とステージの両方を対象とする意味的Π除去。
  関数と適切な引数の候補所属から、チェック済み代入後の余域の
  解釈と適用の候補所属が従う。

残りの目標は `NativeClosedFundamental`：
閉じた任意の型付け `HasType (emp_ctx sf tf) M T` から、
ある序数層と候補について `NativeRedTyAt rank T R /\ R M` を導くこと。
それが得られると `native_canonicity_from_semantic_fundamental` および
`native_type0_empty_from_fundamental` により、ネイティブ体系全体の
弱頭 canonicity と最下位宇宙の非可住性が従う。この前提は依然として
未証明であり、グローバルな公理として導入していない。意味的な証明経路
では別途一般の subject reduction を仮定する必要はない。

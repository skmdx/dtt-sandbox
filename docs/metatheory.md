# メタ理論と決定手続き

[現行カーネル](unified_tape_syntax.md) の `HasType`、`Step`、`Contract1` について機械検証済みの結果をまとめる。ここで列挙する主要定理は追加公理を要求しない。証明の補助表現を含む全依存モジュールを Rocq のカーネル検査対象とする。

## スコープ経路・境界編集・型付きフレーム

構文や型判断の規則を増やさず、既存の核を経路とセルの合成として整理している。

| 定理・定義 | 検証内容 |
| --- | --- |
| `AlgebraicSyntax.Algebraic.tape_para_prepend` | 共通のテープ走査をセル境界で展開する再帰式。構造・スコープ検査、引き上げ、編集、並列展開、真正縮約列挙が同じ走査定義に基づく |
| `NativeBoundary.path_action_append_fields` / `scoped_prefix` | スコープ作用の経路連結との一致、各副枝の検査と継続の深さの分離 |
| `local_origin_introduced` / `local_origin_inherited` / `local_origin_out_of_scope` / `introduced_slot_position_origin` | 局所 index が経路内の束縛・入口からの参照・スコープ外のどれかを分類し、経路内束縛の位置も特定する |
| `project_local_domain` / `project_free_domain` / `project_padding` / `context_path_depth` | 文脈射影と拡張・パディングの等式、および文脈遷移列の深さと合成作用の一致 |
| `NativeBoundary.entrance_inverts` | 入口由来の参照の復元と出現箇所での再構成 |
| `NativeBoundary.boundary_origin_exact` | 入口参照の実行時復元と深さ付き由来分類の一致（入口の範囲条件つき） |
| `NativeFrameAlgebra.frame_path_scope_action` | フレーム列の文脈遷移の深さと経路作用との一致 |
| `boundary_lift_exact` / `boundary_unlift_checked_exact` / `boundary_sub_checked_exact` / `boundary_shift_checked_exact` | 境界編集から実装した引き上げ・逆引き上げ・局所代入・自由座標移動が既存の演算と一致 |
| `boundary_free_checked_exact` | 局所参照のない適合像への自由代入が既存演算と一致 |
| `boundary_lift_absent` / `boundary_lift_zero` | 対象参照のない引き上げと量0の引き上げは恒等（内部表現不要） |
| `NativeBoundary.boundary_raw_identity` / `boundary_apply_identity` | 生構文の恒等則と構造検査付き恒等則 |
| `rename_raw_compose` / `boundary_checked_rename_compose` | 最初の改名が自由・局所の種類を保存するときの改名合成則 |
| `rename_raw_structural` | 生構文の改名の全域性と構造妥当性の保存 |
| `NativeFrameAlgebra.typed_frame_path_compose` / `typed_frame_path_split` / `typed_frame_path_defeq` | 型付き一穴フレームの連結・分解、比較型を保持した合同 |
| `contract_steps_plug_frames` / `steps_plug_frames_scoped` | 真正縮約列の合同、スコープ側条件付き並列簡約列の合同 |

任意の境界編集での項像挿入は経路上の局所束縛を数えて捕獲回避的に行う。ただし像のスコープ・保持軸への適合・型の妥当性は別途必要であり、この一般化自体から任意の境界編集のスコープ保存・型保存・合成則が従うわけではない。型付きフレームの合成には中間の文脈、二つの穴埋め項と共通型の一致が必要である。

## グレード付き所属・文脈拡張・再添字付け

従来の宣言と型規則を置き換えるのではなく、所属を基礎とする共通の代数として整理している。グレードは半順序、可視性は下方閉集合、宣言族は各グレードに固有の型を持つリストである。一点ごとの等式を使うため、関数外延性を追加しない。

| モジュール・主要定理 | 検証内容 |
| --- | --- |
| `NativeMembership.restrict_member` / `restrict_indexed` / `restrict_extend` | 宣言の所属・添字の保存と、可視性による制限と拡張の保持・破棄の等式 |
| `restrict_dependency` / `restrict_count_action` / `extend_count_action` | 依存先のグレードが宣言のグレード以下なら、可視宣言の依存先も保持する。宣言数は従来のスコープ作用の形で更新できる |
| `diamond_visibility_exact` / `context_projection_indexed` | 現行の四グレードの下方閉集合は全体または五種類のシールに限られる。既存文脈の射影と所属・添字が一致 |
| `context_push_local_stage` / `context_grade_count_local` / `context_grade_count_free` | 局所ステージ拡張では既存局所項宣言の型の lift を明示してから挿入する。宣言数は両軸の局所・自由拡張と一致 |
| `NativeMembership.formation_check` / `member_check` / `member_raw_check` / `formation_context_equiv` | 種類付き形成・所属と既存の `Check`、形成による文脈の構築と `WfCtx` の同値 |
| `declaration_lookup_member` / `declaration_extension_member` | 整形式文脈での宣言参照が実際の所属を与え、整形式な拡張で生成した参照も所属する |
| `NativeMembershipRegression.ex_domain_formation` / `ex_domain_no_member` | 各評価では区間が非空で形成できても、全評価に共通する単一の構文的要素は存在しない例 |
| `NativeComprehension.assignment_forget_extend` / `assignment_newest_extend` / `assignment_extend_split` / `assignment_split_unique` | 両軸の参照割当が既存参照の割当と最新変数の像に分解できる |
| `NativeComprehension.assignment_forget_apply_natural` / `assignment_extend_apply_beta` | 任意の種類付き割当による編集と lift の自然性、拡張割当から射影した結果の一致（部分関数としての等式） |
| `NativeStageValuation.stage_action_member` / `stage_action_formation` / `stage_action_le` / `stage_action_lt` / `stage_action_compose` | 全ステージ像に共通する一つの評価の引き戻しによる所属・形成・順序の保存と作用の合成 |
| `NativeMembershipTransport.reindex_path_typing` / `reindex_path_check` / `reindex_path_member` / `reindex_path_formation` | 型付きの射影・要素による切断・シールの忘却から生成される経路が型付け・検査・所属・形成を保存 |
| `stage_valuation_comprehension` / `membership_generic_variable` / `membership_comprehension_beta` | 拡張文脈の評価と元の評価＋宣言を満たす値の同値、生成変数の所属、要素による切断と射影のβ則 |
| `local_declaration_member` / `free_lookup_membership_origin` / `projected_local_declaration_member` | 局所位置の保存宣言から index+1 回の宣言 lift による所属、自由参照のキーと宣言の所属、可視グレードの射影後の所属 |
| `membership_abstract` / `membership_apply` | 両軸の所属・形成を用いたλ導入・適用の既存型判断との対応 |
| `NativeTypedAssignment.typed_assignment_local_split` / `typed_assignment_extend` / `assignment_pair_unique` | 整形式な局所文脈拡張の型付き割当を、元の文脈への割当と新要素の所属に分解でき、逆に対を一意に（点ごとの等式で）構成できる |
| `typed_assignment_projection` / `typed_assignment_section` / `reindex_step_typed_assignment` | 射影と切断、および型付き再添字付けの各生成子が実際に型付き割当を与える |
| `NativeMembershipRegression.padding_changes_fresh_reference` | 宣言族の等式だけでは自由キー生成器の状態が一致しない例 |

ステージの弱化・代入断面・文脈埋込における従来の評価引き戻しは、それぞれ `stageweak_membership_action`、`stage_slice_membership_action`、`embedding_membership_action` として共通の作用を実際に使用する。再添字付けでのランク・宣言の変換も `reindex_path_stage_action` を通じて同じ作用から得られる。

**範囲:** 自由参照のスコープ検査は宣言数ではなく有無を用い、自由座標のキーとカーソルは別に保存される。抽象グレード代数は新しいシールを追加しない。割当の種類は保証されても任意の像のスコープや型は保証されない。上記の生成経路の型保存に加え、以下のシール整合割当に対する保存を証明している。シール整合性のない任意の割当や全ての文脈射の完全な特徴付けを主張しない。


型付き割当 `TypedAssignment C D rho` は、C の宣言検索に成功する各参照について、D において宣言を再添字付けした型・ステージ域に像が所属することを保証する。一般の型付き割当の型保存は、シール下で可視性を失う像の反例により偽である。シール整合性を追加した場合は、生成子の経路に限らず任意の割当に対して型判断保存が成立する。局所拡張の内包則・対の一意性はその点ごとの割当等式について証明した。

### 割当の可視性・スコープ保存・型保存

| モジュール・主要定理 | 検証内容 |
| --- | --- |
| `NativeTypedAssignment.unrestricted_typed_assignment_fails_seal_transport` | 整形式な文脈間の型付き割当と型付き項でも、シール下の編集結果がいかなる型も持たなくなる反例 |
| `NativeAssignmentBinder.seal_assignment_typing` / `seal_assignment_check` | 任意のシール整合割当に対する実行成功・型判断および検査判断の保存、追加の局所保存則の仮定なし |
| `seal_compatible_identity` / `seal_compatible_project_closed` / `seal_compatible_pointwise` | 全射影下で型付き割当であるという追加条件の恒等・射影・点ごとの等式に関する閉性 |
| `seal_compatible_projection` / `seal_compatible_section` / `seal_compatible_restriction_inclusion` | 型付き再添字付けの全生成子がシール整合的な条件を満たす |
| `retained_stage_section_positive` | 局所ステージを保持するシール下でも、自由ステージ像への切断が実際に実行される正の例 |
| `reindex_path_seal_compatible` / `seal_compatible_path_compose` / `seal_compatible_path_project` / `assignment_path_append` | 生成経路のシール整合的な割当列による実行、列の連接と射影 |
| `NativeGradeScopedAssignment.grade_assignment_preserves_scope` | グレード以下の像のスコープを保証すると、任意の生スコープ内の項の編集が成功しスコープを保存する |
| `grade_scoped_identity` / `grade_assignment_restrict` / `grade_assignment_principal` | 恒等割当、シール・主下方閉集合による制限の互換性 |
| `grade_assignment_compose_image` / `grade_assignment_compose_closed` | 生スコープの各有効ポートの像を順に編集でき、合成像もグレード整合的 |
| `NativeTypedAssignment.seal_compatible_declared_support` | シール整合割当の宣言された参照像は、その参照のグレード以下の文脈でスコープ整合する |
| `seal_compatible_scope_on_covered_refs` | スコープ上利用可能な参照が実際に宣言されているという追加条件のもとで、シール整合割当が生スコープを保存する |
| `NativeTypedAssignment.typed_assignment_stage_action` / `typed_assignment_stage_formation` / `typed_assignment_stage_member` | 任意の型付き割当から一つの妥当な評価の引き戻しを構成し、ステージの形成・所属・順序を保存する |

`SealCompatibleAssignment` は型付きの宣言参照に関する全射影での条件であり、`GradeScopedAssignment` は生スコープ内の参照全てに関する別の条件である。実際の宣言への参照については主下方閉集合への射影からグレード制約を導出できる。生の自由参照のスコープ検査自体はキーの宣言存在を検査しないため、この区別は重要である。ステージの意味論的所属は任意の型付き割当について保存し、任意のシール整合的割当の一般の項型保存も成立する。一方、グレード整合的割当に限って、像の合成だけでなく実際の編集の合成が成立する。

- `grade_assignment_fusion`: `GradeScopedAssignment x y rho`、`GradeScopedAssignment y z sigma`、`scoped b x M=true` から、`bind_opt (assignment_apply rho M) (assignment_apply sigma) = assignment_apply (assignment_compose rho sigma) M`。
- `typed_free_support` と `seal_compatible_scope_typed`: 型付き項では全自由参照が宣言済み。未宣言自由キーに閉じた既定像を与えても型付き項の編集は変わらないため、シール整合性だけから型付き項の編集成功とスコープ保存を導ける。生構文一般の場合のキー範囲条件とは区別する。
- `grade_assignment_lift_exchange` と `grade_assignment_sub_exchange`: 同じ合成則を射影・切断の割当に適用した交換則。

## 簡約・合流性・型保存

- `Canonicity.raw_confluence`: 生構文妥当な項の論理的並列簡約の合流性。完全並列展開・peel・三角性・diamond・多段の合流をネイティブ構文で証明し、旧数値表現を全廃した。変換の推移性、Πの変換時のドメイン・余域の分離、宇宙の変換時のステージ同一性を利用できる。
- `NativeStrictReduction.contract1_sound` と `parallel_sequentializes`: 真の一縮約から論理的並列簡約への対応（生構文のスコープ条件付き）と、並列簡約の有限真正縮約への逐次化。
- `NativeSubjectReduction.native_typed_substitution`: 項・ステージの両束縛軸について、適合する引数の代入が型付けを保存する。
- `native_type_validity_proven`: 型付き項の型は、ある宇宙に属する。
- `NativeTypingScope.native_scope_sub_at`: ネイティブセルの構造帰納法によるスコープ保存。両軸の lift・sub のスコープ保存とそこからの型付きスコープ規則は、内部数値表現に依存しない。
- `NativeTypingScope.native_step_scope_direct`: ネイティブの並列簡約がスコープを保存することも、数値表現へ移送せずに証明している。
- `native_contract_subject_reduction_proven`、`native_subject_reduction`、`native_subject_reduction_steps`、`native_contract_subject_reduction_steps`: 真の一縮約、並列簡約、および両者の閉包の型保存。自由・局所の項・ステージとシールを全て含む。

型妥当性と型保存の中心となる命題は次の形。

```text
HasType C M T  ->  exists s, HasType C T (univ s)
HasType C M T  ->  Step M N  ->  HasType C N T
HasType C M T  ->  Steps M N ->  HasType C N T
```

証明は両軸任意カットオフの弱化、文脈変換・埋込、シール射影の整形式性、型付き代入に基づく。ステージ代入は `StageSlice` による評価の引き戻しを用いる。

### 型判断移送の共通化

- `NativeTypingTransport.transport_typing_mutual`、`transport_check`、`transport_typing`: 明示した局所移送則 `TypingTransportLaws` から、検査・型判断を相互帰納法で保存する。
- `identity_transport_laws`、`identity_typing_transport`: 項を変更しない文脈関係に対する専用アダプタ。
- `term_weakening_mutual`、`stage_weakening_mutual`、`embedding_typing_mutual`、`local_change_typing_mutual`、`typed_term_substitution_mutual`、`stage_substitution_typing_mutual`: 既存の六つの相互帰納証明を共通定理のインスタンスに置き換えた。公開定理の命題は変えていない。
- `NativeLiftAlgebra.native_lift_comm_same`、`native_lift_comm_distinct`: 任意の生項に対する同軸・異軸の lift の交換則（同軸ではカットオフの順序条件）。数値内部表現を経由せず直接証明する。

共通移送定理の依存先は判断核であり、各アダプタへの循環依存はない。個別の証明義務は局所則に移されるので、ソース行数の減少は一般には保証されない。シール整合条件を満たさない任意の型付き割当をこの枠に入れられるわけではない。

## Canonicity

`NativeCanonicityFull.v` の定理は空文脈 `emp_ctx sf tf` を対象とする。

| 定理 | 結果 |
| --- | --- |
| `native_canonicity` | 型付き閉項が `Steps` により弱頭正規な値へ到達。値はリテラル宇宙、両軸のΠまたはλ |
| `NativeSubjectReduction.native_typed_head_canonicity` | 到達した弱頭標準形も元と同じ型を持つ |
| `native_universe_canonicity` | 宇宙型ならリテラル宇宙またはΠへ到達 |
| `native_function_canonicity` | Π型なら対応する束縛軸のλへ到達 |
| `native_universe_rank_canonicity` | リテラル宇宙型から到達するリテラル宇宙のランクは型のランクより厳密に小さい |
| `native_type0_consistency` | 閉じた最下位宇宙は非可住 |

閉項の到達性・宇宙・関数の標準形は、強正規化による弱頭評価の終了、型保存、型付き弱頭形の分類を組み合わせた `native_typed_canonical_reduct` から導く。宇宙ランクの厳密性も型保存と既存のランク反転から従う。弱い論理関係自体の健全性や任意の意味環境における非可住性定理は独立した意味論的主張として維持する。

通常のソース計算についても `SurfaceCanonicityFull.v` で対応する canonicity と `TypeAt 0` の非可住性、および elaboration 後の canonicity を証明している。独立した Surface 論理関係の実装を廃止し、型保存・簡約反映・ネイティブの定理から導出する。

## 強正規化と無矛盾性

`NativeSNFull.native_strong_normalization`:

```text
HasType C M T -> ContractSN M
```

任意の文脈における型付き項を対象とする。自由・局所の項変数とステージ変数、任意のシール、型注釈内と束縛下の縮約を含む。

`ContractSN M` は `Contract1 M N` の逆向き関係に関する accessibility。反射的な並列簡約そのものではない。開いた reducibility candidates と自由項変数を許す一つの意味環境を用い、自由変数を含まない場合はその制限として導出する。自由ステージを評価する変換が型付けと真正縮約を保存し、強正規化を反映することから一般文脈へ拡張している。`SurfaceStrongFundamental.surface_strong_normalization` により通常のソース計算の強正規化も証明済み。ソースの任意の `Beta1` がネイティブの `Contract1` に移ることを示す `elaborate_beta1` と accessibility の引き戻しを使う。

`NativeSNFull.v` の主な帰結:

- `native_no_infinite_reduction`: 無限の真正縮約列は存在しない。
- `native_strict_parallel_normalization`: 非反射的な並列簡約も強正規化する。
- `native_head_eval_terminates` と `native_full_eval_terminates`: 型付き項では決定的な弱頭・全評価器に十分な燃料が存在する。
- `native_full_normal_form` と `native_unique_full_normal_form`: 全正規形が存在し、一意である。

全評価器 `contract_eval` は一縮約の有限列挙 `contract_successors` から決定的に次を選ぶ。燃料切れの `None` は十分な燃料がまだ与えられていないことを示す。既に強正規化を保証できる入力には `native_normalize_acc` が燃料不要の正規化を提供する。

`NativeCanonicityFull.v` は体系内部の型 `native_false = Π(A : U_1). A` が `U_2` に属しながら空文脈で非可住であることを証明している（`native_false_is_type`、`native_false_uninhabited`、`native_consistent`）。これは最下位宇宙や任意に選んだ基底記号に関する言明だけでなく、体系内部の空型による無矛盾性である。`native_no_false_equality` はその空型での型付き等式も存在しないことを与える。

## 決定可能性：実装・証明済みの正確な範囲

| 項目 | モジュール・入口 | 前提と意味 |
| --- | --- | --- |
| ステージ式・宣言の整形式性、順序、所属、区間の非空性 | `NativeStageDecision` の `native_stage_wf_dec`、`native_stage_decl_wf_dec`、`native_stage_le_dec`、`native_stage_lt_dec`、`native_stage_in_dec`、`native_inhabited_dec` | 評価に関する差分論理の量化消去と完全な反映定理。任意の文脈で成立 |
| 真の縮約の列挙・正規性 | `NativeStrictReduction.contract_successors_exact`、`contract_normal_dec` | 有限構文から全一縮約を列挙、縮約可能性と正規性を決定 |
| 変換・累積性 | `NativeConversionDecision.native_typed_conv_dec`、`NativeSubjectReduction.native_cumul_dec_certified` | 型付きであることが分かっている項同士の `Conv` / `Cumul`。正規化と正規形の比較 |
| 有限導出証明書 | `NativeTypingCertificates` | `WfCtx` / `Check` / `HasType` の証明書検査の健全性・完全性。変換証明書は共通還元先と有限縮約列 |
| 半決定可能性 | `NativeTypingCertificates.native_judgment_semidecidable`、`native_typing_semidecidable` | 有限証明書を網羅的に列挙。正の判断は十分な予算で必ず受理されるが、否定の探索の停止は保証しない |
| 正規項の型検査 | `NativeFormationDecision.native_raw_normal_check_dec` | 項が `ContractNormal` であり、期待型が何らかの宇宙に属するという証明を持つ場合。期待型自体は非正規でもよい |
| 正規項・正規期待型の型検査 | `NativeFormationDecision.native_raw_normal_both_dec` | 文脈の `WfCtx` と項・期待型の `ContractNormal` が前提。期待型の妥当性も内部で決定する |
| ステージ宣言だけの文脈 | `NativeStageDecision.native_stage_only_wf_dec` | 自由・局所ステージ、任意のカーソルとパディングを持つ文脈の `WfCtx`。項宣言なし |

正規形の型検査では、型付き正規項が宇宙・Π・λ・変数を頭部とする中立適用の構文に必ず入ることを `typed_normal_encoding` で証明する。構文解析 `parse_normal` はその像上で完全であり、型付き正規項になり得ない構文を排除できる。中立項には `native_neutral_synth` が累積性に関する主型を与え、型注釈を含むλは正規Π型とのドメイン比較と本体検査で扱う。

`NativeFreeContextPop.free_ctx_pop_iff` は混在する自由宣言の文脈整形式性を、最後の宣言を取り除く有限探索に還元する。ただし項・ステージ局所宣言が混在する一般文脈の整形式性の全決定手続きは完成していない。

## 未解決の範囲と現在の基盤

**任意の生構文の `HasType C M T` の全決定手続き（正負とも有限停止）は未証明**。既に型付きと判明した項の正規化は停止するが、型付きかを調べる任意の入力の正規化が停止するとは限らない。また、一回の型付けが存在する場合でも唯一の主型が存在するとは限らない。`NativeSubjectReductionRegression.no_principal_cumulative_type` は `λ(x : U_1). U_0` の二つのΠ型に対する主型の非存在を証明する。Π内部の共変累積性はなく、これは型保存の反例でも決定不能性の証明でもない。

一般型検査へ向けた次の基盤を証明済み:

- `NativeRankSkeleton`: 序数 tier・有限 offset を消去した同じ骨格を持つ生整形式項では強正規化性が同じ。`typed_rank_skeleton_normalization` により型付きの一つのランク割当てから同じ骨格全体の正規化終了性を導ける。
- `NativeSymbolicDifferenceLogic` / `NativeSymbolicStageDecision`: 記号的ランク・offset を残して評価変数を消去し、具体化と量化消去の一致、および `StageLe` / `StageLt` のパラメータのみの制約への変換を検証。
- `NativeLinearFeasibility`: 二進桁を読み取る残差遷移と線形不等式の同値性、残差の一様有界性、および有限状態グラフ上の到達可能性判定。

残る課題は、有限個のステージ基底候補と記号的ランクからなる型スキームを完全に生成し、制約付き正規化・型検査へ接続すること、および残る線形式・Boolean 制約全体の充足性判定を構成すること。これらの個別補題は任意の生構文の型検査が既に決定可能であることを意味しない。

`DefEq` には型付きηと合同が含まれる。β・シールによる `Conv` の決定定理をそのまま適用できないため、一般の `DefEq` の決定可能性も未証明である。

## 検証方法

[_CoqProject](../_CoqProject) で列挙されたソースから Rocq のビルドを行う。主要定理の依存公理は `Print Assumptions`、カーネル検査は `rocq check` で確認する。例えば:

```coq
From VTape Require Import NativeSNFull NativeSubjectReduction NativeFormationDecision.
Print Assumptions native_strong_normalization.
Print Assumptions native_subject_reduction.
Print Assumptions native_raw_normal_both_dec.
```

[CI ワークフロー](../.github/workflows/rocq-proof-check.yml) が、固定した Rocq 環境でこの検証を実行する。

### 旧内部表現の廃止

グレード整合的な割当の合成に加えて、自由参照を変えず構造的に妥当な局所割当についての合成則と、両軸任意カットオフの β 交換を証明した。これにより、構造妥当性だけを要求する従来の代入交換補題もネイティブの証明で置換し、数値表現と変換橋の8モジュールを削除した。旧内部表現への変換等式は、その表現の削除に伴い不要になった。

### 証明の再利用とモジュール統合

自由項変数なしの強正規化は、自由項変数を許す同一の fundamental lemma の特殊ケース。Surface の型付き強正規化と canonicity は、独立した候補意味論を持たずネイティブ体系から導出する。通常・記号的な差分論理はパラメータ化した同じアルゴリズムを用い、旧形成・検査の再帰手続きも一般正規形チェッカーに統合した。

束縛下のシール整合型付き割当は `seal_compatible_under` により閉じている。項の実行上の輸送則としてヘッド・適用・シールと、束縛・Π・宇宙ランクの構文的再構成則も証明した。
`assignment_transport_laws` は割当に対する局所的なβ代入の交換および累積性の輸送という二つの条件のみから共通型輸送を構成する。
`seal_assignment_typing_conditional` はこの二条件の下で一般の型保存を与える。現在は両条件を定理として構成できるため、追加の輸送則を仮定しない `seal_assignment_typing` と `seal_assignment_check` が成立する。

- `grade_assignment_beta_exchange`: 束縛下の割当と切断の交換を、合成像の一点ごとの等式から導く。
- `grade_assignment_step`, `grade_assignment_steps`, `grade_assignment_conv`: グレード整合割当はスコープ内で並列簡約とその閉包・変換可能性を保存する（ターゲットの自由スコープは通常の0/1範囲）。
- `assignment_cumul_typed`: 型付けされた両端点について補完割当と元の割当が一致すること、およびステージ順序の保存から累積性を導く。左辺の型付け証拠は実際の累積性規則から渡す。未宣言の自由キーを含む左辺まで要求した旧条件は偽である（`UntypedCumulativityRegression.untyped_left_cumul_transport_false`）。

旧モジュールを直接 Import していた場合、次の移動先を用いる。主要な公開定理の命題は維持したが、論理名前空間は統合先に変更される。

| 統合先 | 旧モジュール |
| --- | --- |
| `NativeAssignmentBinder` | `NativeAssignmentRules`, `NativeAssignmentRulesExtra` |
| `NativeAssignmentFusion` | `NativeAssignmentInstances`, `NativeCutoffAssignments` |
| `NativeBoundary` | `NativeBoundaryLaws`, `NativeScopePath` |
| `NativeCanonicity` | `NativeCanonicityProgress` |
| `NativeCanonicityFull` | `NativeConsistency`, `NativeFundamentalConsequences` |
| `NativeCanonicityShapes` | `NativeCanonicityScope` |
| `NativeCoherence` | `NativeReducibilityTransfer`, `NativeSemanticElimination` |
| `NativeComprehension` | `NativeAssignmentNaturality` |
| `NativeContextConversion` | `NativeContextEmbedding` |
| `NativeDifferenceLogic` | `NativeSymbolicDifferenceLogic` |
| `NativeFormationDecision` | `NativeNormalValidityDecision` |
| `NativeFreeStageTyping` | `NativeFreeStageClosure`, `NativeFreeStageEvaluation` |
| `NativeFreeTermEnvironment` | `NativeFreeTermEnvironmentHelpers` |
| `NativeLocalInstantiation` | `NativeClosureCongruence`, `NativeInstantiationAlgebra`, `NativeStageInstantiation` |
| `NativeMembership` | `NativeGradeAlgebra` |
| `NativeParallelDevelopment` | `NativeLiftSubBefore`, `NativeParallelCompatibility`, `NativeParallelPeelSub`, `NativeParallelSubstitution`, `NativeScopedBeta` |
| `NativeReducibility` | `NativeOrdinalTower`, `NativeReducibilityTower` |
| `NativeSNFundamental` | `NativeFreeTermSNDef`, `NativeFreeTermSNFundamental`, `NativeFreeTermSNIntroduction` |
| `NativeSNInterpretation` | `NativeSNArgCoherence` |
| `NativeSemanticEnvDef` | `NativeClosureLawsProof`, `NativeSemanticEnvironmentBase`, `NativeSemanticEnvironmentPush` |
| `NativeStageDecision` | `NativeStageContextDecision`, `NativeSymbolicStageDecision` |
| `NativeStageSubstitutionTyped` | `NativeStageSubAlgebra`, `NativeStageSubContext` |
| `NativeStageValuation` | `NativeContextProjection`, `NativeStageBounds`, `NativeStageMembershipAction` |
| `NativeStrictReduction` | `NativeContractEnumeration` |
| `NativeTermWeakening` | `NativeStageWeakening` |
| `NativeTypeValidity` | `NativeTypeValidityBounds` |
| `NativeTypedAssignment` | `NativeAssignmentStageAction`, `NativeSealAssignment`, `NativeSealSupport` |
| `NativeTypingCertificates` | `NativeCertificateEnumeration` |
| `NativeTypingScope` | `NativeReductionScope`, `NativeScopeOperations`, `NativeTypingScopeTransfer` |
| `SurfaceInstantiationReduction` | `SurfaceCoherence`, `SurfaceInstantiation` |

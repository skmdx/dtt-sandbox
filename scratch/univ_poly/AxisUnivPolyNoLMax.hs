module Main where

import Control.Applicative ((<|>))
import Data.Either (isLeft)

-- ============================================================================
-- 1. 構文定義（Int / Level / Sort / Prop / LMax すべて不使用、全8コンストラクタ）
-- ============================================================================

data Axis
  = Var               -- 束縛変数の軸 (Atom Var = 1,  Shift Var = ↑ : 文脈弱化)
  | Univ              -- 宇宙階層の軸 (Atom Univ = 0, Shift Univ = △ : レベル/宇宙 +1)
  deriving (Eq, Show)

data Term
  = Atom Axis         -- 各軸の基底元 (Atom Var = 先頭変数 1, Atom Univ = 基底レベル 0)
  | Lvl               -- 有限宇宙レベルの型 (Lvl : U 0)
  | U Term            -- レベル付き可述的宇宙 (U l : U (l[△]))
  | UOmega            -- 宇宙多相型を分類する超限宇宙の基底 (Uω : Uω[△])
  | A Term Term       -- t u : 関数適用（項適用・レベル適用を統一）
  | L Term Term       -- λ(x : A). t : ラムダ抽象（項抽象・レベル抽象を統一）
  | Pi Term Term      -- Π(x : A). B : 依存関数型（Π型・宇宙多相 ∀(ℓ : Lvl). B を統一）
  | S Term Subst      -- t[s] : 明示的代入
  deriving (Eq, Show)

data Subst
  = Slash Term        -- u/     : 先頭変数の置換（項・レベル共通）
  | Lift Subst        -- ⇑(s)   : 束縛子下への代入の持ち上げ（項・レベル共通）
  | Shift Axis        -- ↑_ax   : Var軸の弱化シフト (↑) または Univ軸の +1 シフト (△)
  deriving (Eq, Show)

isVarSubst :: Subst -> Bool
isVarSubst (Slash _)    = True
isVarSubst (Shift Var)  = True
isVarSubst (Lift s)     = isVarSubst s
isVarSubst (Shift Univ) = False

isClosedConst :: Term -> Bool
isClosedConst (Atom Univ) = True
isClosedConst Lvl         = True
isClosedConst UOmega      = True
isClosedConst _           = False

isOmegaSort :: Term -> Bool
isOmegaSort UOmega             = True
isOmegaSort (S t (Shift Univ)) = isOmegaSort t
isOmegaSort _                  = False

isSort :: Term -> Bool
isSort (U _) = True
isSort t     = isOmegaSort t

-- ============================================================================
-- 2. 簡約規則（βυ-簡約：LMax 削除により自由単項レベル代数のみとなり完全正規形が一意）
-- ============================================================================

upsilonRootStep :: Term -> Maybe (String, Term)
upsilonRootStep term =
  case term of
    -- 1. 文脈代入 (Var軸) の構造分配
    S (A a b) s               | isVarSubst s -> Just ("App",        A (S a s) (S b s))
    S (L tyA a) s             | isVarSubst s -> Just ("Lam",        L (S tyA s) (S a (Lift s)))
    S (Pi tyA tyB) s          | isVarSubst s -> Just ("Pi",         Pi (S tyA s) (S tyB (Lift s)))
    S (U l) s                 | isVarSubst s -> Just ("USubst",     U (S l s))
    S (S t (Shift Univ)) s    | isVarSubst s -> Just ("UShiftComm", S (S t s) (Shift Univ))

    -- 2. 閉じた基底定数上の文脈代入消去
    S c s | isClosedConst c && isVarSubst s  -> Just ("ConstSubst", c)

    -- 3. Var軸の境界消去規則
    S (Atom Var) (Slash u)                   -> Just ("FVar",       u)
    S (S t (Shift Var)) (Slash _u)           -> Just ("RVar",       t)
    S (Atom Var) (Lift s)     | isVarSubst s -> Just ("FVarLift",   Atom Var)
    S (S t (Shift Var)) (Lift s)
                              | isVarSubst s -> Just ("RVarLift",   S (S t s) (Shift Var))

    -- 4. Univ軸の +1 シフト (△) の宇宙押し込み
    S (U l) (Shift Univ)                     -> Just ("UShiftUniv", U (S l (Shift Univ)))

    _ -> Nothing

rootStep :: Term -> Maybe (String, Term)
rootStep term =
  case term of
    A (L _tyA a) b -> Just ("Beta", S a (Slash b))
    _              -> upsilonRootStep term

step :: Term -> Maybe (String, Term)
step t = rootStep t <|> contextStep t

contextStep :: Term -> Maybe (String, Term)
contextStep term =
  case term of
    A a b ->
      case step a of
        Just (r, a') -> Just (r, A a' b)
        Nothing ->
          case step b of
            Just (r, b') -> Just (r, A a b')
            Nothing      -> Nothing
    L tyA a ->
      case step tyA of
        Just (r, tyA') -> Just (r, L tyA' a)
        Nothing ->
          case step a of
            Just (r, a') -> Just (r, L tyA a')
            Nothing      -> Nothing
    Pi tyA tyB ->
      case step tyA of
        Just (r, tyA') -> Just (r, Pi tyA' tyB)
        Nothing ->
          case step tyB of
            Just (r, tyB') -> Just (r, Pi tyA tyB')
            Nothing        -> Nothing
    U l ->
      case step l of
        Just (r, l') -> Just (r, U l')
        Nothing      -> Nothing
    S a s ->
      case step a of
        Just (r, a') -> Just (r, S a' s)
        Nothing      -> Nothing
    Atom _ -> Nothing
    Lvl    -> Nothing
    UOmega -> Nothing

-- ============================================================================
-- 3. 正規化・1行の構文的同値判定・4行の単項レベル順序と累積的部分型判定
-- ============================================================================

headStep :: Term -> Maybe Term
headStep t =
  case rootStep t of
    Just (_, t') -> Just t'
    Nothing ->
      case t of
        A a b -> (\a' -> A a' b) <$> headStep a
        S a s -> (\a' -> S a' s) <$> headStep a
        _     -> Nothing

whnf :: Term -> Term
whnf t = maybe t whnf (headStep t)

normalize :: Term -> Term
normalize t =
  case step t of
    Just (_r, t') -> normalize t'
    Nothing       -> t

-- LMax が存在しないため、βυ-同値判定は再び「正規形同士の構文的等価性 (==)」の1行で完結する
conv :: Term -> Term -> Bool
conv a b = normalize a == normalize b

-- 正規レベル鎖（0[△]^j または 中立項 e[△]^k）間の順序判定 (l1 <= l2)
lvlLeqNorm :: Term -> Term -> Bool
lvlLeqNorm a b | isOmegaSort a || isOmegaSort b    = False
lvlLeqNorm (Atom Univ) _                           = True
lvlLeqNorm (S a (Shift Univ)) (S b (Shift Univ))   = lvlLeqNorm a b
lvlLeqNorm a (S b (Shift Univ))                    = lvlLeqNorm a b
lvlLeqNorm a b                                     = a == b

subTypeNorm :: Term -> Term -> Bool
subTypeNorm t1 t2
  | t1 == t2 = True
  | (U l1, U l2) <- (t1, t2) = lvlLeqNorm l1 l2
  | U _ <- t1, isOmegaSort t2 = True
  | isOmegaSort t1, S t2' (Shift Univ) <- t2, isOmegaSort t2' = subTypeNorm t1 t2'
  | (Pi a1 b1, Pi a2 b2) <- (t1, t2) = a1 == a2 && subTypeNorm b1 b2
  | otherwise = False

subType :: Term -> Term -> Bool
subType a b = subTypeNorm (normalize a) (normalize b)

-- ============================================================================
-- 4. 型検査器（LMax なしソート半順序の正確な最小上界 ∨_S による最小型推論）
-- ============================================================================

data Context
  = Empty
  | Extend Context Term
  deriving (Eq, Show)

inferSort :: Context -> Term -> Either String Term
inferSort ctx ty = do
  s <- infer ctx ty
  let s' = whnf s
  if isSort s'
    then Right s'
    else Left ("Expected a universe (U l or Uω[△]^k), but got: " ++ show s')

strengthenNorm :: Term -> Maybe Term
strengthenNorm t =
  let t' = normalize (S t (Slash UOmega))
  in if normalize (S t' (Shift Var)) == t
       then Just t'
       else Nothing

-- 具体的レベル 0[△]^m の基底 0 を項 t に置換して t[△]^m を作る（Int 不使用の単項オフセット加算）
addConcrete :: Term -> Term -> Maybe Term
addConcrete (Atom Univ)        t = Just t
addConcrete (S c (Shift Univ)) t = (\r -> S r (Shift Univ)) <$> addConcrete c t
addConcrete _                  _ = Nothing

-- LMax なしレベル半順序における最小上界 (lub):
-- 0[△]^j と e[△]^k の最小上界 e[△]^max(j,k) を正確に構成し、異なる中立基底同士のみ Nothing を返す
chainMax :: Term -> Term -> Maybe Term
chainMax a b
  | lvlLeqNorm a b = Just b
  | lvlLeqNorm b a = Just a
chainMax (S a (Shift Univ)) (S b (Shift Univ)) =
  (\m -> S m (Shift Univ)) <$> chainMax a b
chainMax a b = addConcrete a b <|> addConcrete b a

-- LMax なしソート半順序 (S, ≼) における正確な最小上界 s1 ∨_S s2（主部簡約と代入保存を保証）
sortMax :: Term -> Term -> Term
sortMax s1 s2
  | subTypeNorm s1 s2 = s2
  | subTypeNorm s2 s1 = s1
  | (U l1, U l2) <- (s1, s2) =
      case chainMax l1 l2 of
        Just l  -> U l
        Nothing -> UOmega
  | otherwise = UOmega

upsilonHeadStep :: Term -> Maybe Term
upsilonHeadStep t =
  case upsilonRootStep t of
    Just (_, t') -> Just t'
    Nothing ->
      case t of
        S a s -> (\a' -> S a' s) <$> upsilonHeadStep a
        _     -> Nothing

checkSubstValid :: Context -> Subst -> Either String ()
checkSubstValid ctx sub =
  case sub of
    Shift Var ->
      case ctx of
        Extend _ _ -> Right ()
        Empty      -> Left "Shift Var (↑) cannot be applied in an empty context"
    Shift Univ ->
      Right ()
    Slash u -> do
      tyU <- infer ctx u
      _   <- inferSort ctx tyU
      Right ()
    Lift s
      | not (isVarSubst s) ->
          Left "Lift (⇑) applies only to Var-axis substitutions"
      | otherwise ->
          case ctx of
            Extend prev _ -> checkSubstValid prev s
            Empty         -> Left "Lift (⇑) cannot be applied in an empty context"

infer :: Context -> Term -> Either String Term
infer ctx term =
  case term of
    Atom Var ->
      case ctx of
        Extend _prev tyA -> Right (S tyA (Shift Var))
        Empty            -> Left "Unbound variable: Atom Var (1) in empty context"

    Atom Univ ->
      Right Lvl

    Lvl ->
      Right (U (Atom Univ))

    U l -> do
      check ctx l Lvl
      Right (U (S l (Shift Univ)))

    UOmega ->
      Right (S UOmega (Shift Univ))

    Pi tyA tyB -> do
      s1 <- inferSort ctx tyA
      s2 <- inferSort (Extend ctx tyA) tyB
      let s1n = normalize s1
          s2n = normalize s2
      case strengthenNorm s2n of
        Just s2' -> Right (sortMax s1n s2')
        Nothing  -> Right (sortMax s1n UOmega)

    L tyA body -> do
      _s1 <- inferSort ctx tyA
      let ctx' = Extend ctx tyA
      tyB <- infer ctx' body
      _s2 <- inferSort ctx' tyB
      Right (Pi tyA tyB)

    A fn arg -> do
      tyFn <- infer ctx fn
      case whnf tyFn of
        Pi tyA tyB -> do
          tyArg <- infer ctx arg
          if subType tyArg tyA
            then Right (S tyB (Slash arg))
            else Left ("Application type mismatch: expected subtype of "
                       ++ show (normalize tyA)
                       ++ ", but got "
                       ++ show (normalize tyArg))
        other ->
          Left ("Expected a function (Pi type), but got: " ++ show other)

    S t sub ->
      case sub of
        Shift Var ->
          case ctx of
            Extend prev _tyB -> do
              tyT <- infer prev t
              Right (S tyT (Shift Var))
            Empty ->
              Left "Shift Var (↑) cannot be applied in an empty context"

        Slash u -> do
          tyU <- infer ctx u
          _   <- inferSort ctx tyU
          tyT <- infer (Extend ctx tyU) t
          Right (S tyT (Slash u))

        Shift Univ -> do
          tyT <- infer ctx t
          if conv tyT Lvl
            then Right Lvl
            else if isSort (whnf t)
              then Right (S (S t (Shift Univ)) (Shift Univ))
              else Left ("Shift Univ (△) expects a level (Lvl) or universe sort, but got: "
                         ++ show (normalize t) ++ " : " ++ show (normalize tyT))

        Lift s -> do
          checkSubstValid ctx (Lift s)
          case upsilonHeadStep term of
            Just term' -> infer ctx term'
            Nothing    -> Left "Internal error: unreachable upsilon-normal Lift"

check :: Context -> Term -> Term -> Either String ()
check ctx term expectedTy = do
  _ <- inferSort ctx expectedTy
  actualTy <- infer ctx term
  if subType actualTy expectedTy
    then Right ()
    else Left ("Type check failed: expected subtype of "
               ++ show (normalize expectedTy)
               ++ ", but got "
               ++ show (normalize actualTy))

-- ============================================================================
-- 5. コンビネータ定義（2変数 kPoly・3変数 sPoly も LMax なしでそのまま定義・型付け可能）
-- ============================================================================

next :: Axis -> Term -> Term
next ax t = S t (Shift ax)

v1, v2, v3, v4, v5, v6, v7 :: Term
v1 = Atom Var
v2 = next Var v1
v3 = next Var v2
v4 = next Var v3
v5 = next Var v4
v6 = next Var v5
v7 = next Var v6

l0, l1, l2, l3 :: Term
l0 = Atom Univ
l1 = next Univ l0
l2 = next Univ l1
l3 = next Univ l2

star, type0, type1, type2, type3 :: Term
star  = U l0
type0 = star
type1 = next Univ type0
type2 = next Univ type1
type3 = next Univ type2

omega0, omega1 :: Term
omega0 = UOmega
omega1 = next Univ omega0

arr :: Term -> Term -> Term
arr a b = Pi a (next Var b)

iPolyType, iPoly :: Term
iPolyType = Pi Lvl (Pi (U v1) (Pi v1 v2))
iPoly     = L  Lvl (L  (U v1) (L  v1 v1))

-- 2変数宇宙多相 K（LMax なしでも kPolyType : Uω としてそのまま型検査を通る）
kPolyType, kPoly :: Term
kPolyType =
  Pi Lvl
    (Pi Lvl
      (Pi (U v2)
        (Pi (arr v1 (U v2))
          (Pi v2
            (Pi (A v2 v1)
              v4)))))

kPoly =
  L Lvl
    (L Lvl
      (L (U v2)
        (L (arr v1 (U v2))
          (L v2
            (L (A v2 v1)
              v2)))))

-- 3変数宇宙多相 S（LMax なしでも sPolyType : Uω としてそのまま型検査を通り、実体化後は有限宇宙へ降りる）
sPolyType, sPoly :: Term
sPolyType =
  Pi Lvl
    (Pi Lvl
      (Pi Lvl
        (Pi (U v3)
          (Pi (arr v1 (U v3))
            (Pi (Pi v2 (arr (A v2 v1) (U v4)))
              (Pi (Pi v3 (Pi (A v3 v1) (A (A v3 v2) v1)))
                (Pi (Pi v4 (A v4 v1))
                  (Pi v5
                    (A (A v4 v1) (A v2 v1))))))))))

sPoly =
  L Lvl
    (L Lvl
      (L Lvl
        (L (U v3)
          (L (arr v1 (U v3))
            (L (Pi v2 (arr (A v2 v1) (U v4)))
              (L (Pi v3 (Pi (A v3 v1) (A (A v3 v2) v1)))
                (L (Pi v4 (A v4 v1))
                  (L v5
                    (A (A v3 v1) (A v2 v1))))))))))

skiPoly :: Term
skiPoly =
  L Lvl
    (L (U v1)
      (L v1
        (let bFam = L v2 v3
             cFam = L v2 (L v3 v4)
             fArg = A (A (A (A kPoly v3) v3) v2) bFam
             gArg = A (A iPoly v3) v2
         in A (A (A (A (A (A (A (A (A sPoly v3) v3) v3) v2) bFam) cFam) fArg) gArg) v1)))

-- ============================================================================
-- 6. 検証テスト（chainMax による主部簡約テスト・LMax なし多変数 Vec・表現力境界テスト）
-- ============================================================================

-- 1. chainMax (Case C: U_2 ∨_S U_{ℓ+1} = U_{ℓ+2}) の主部簡約 (Subject Reduction) 検証テスト:
--    Γ = (ℓ : Lvl) において (λ(X : U_{ℓ+2}). X -> U_ℓ) U_1 は U_{ℓ+2} に型付けされ、
--    β簡約後の正規形 (U_1 -> U_ℓ) も Uω に逃げず有限ソート U_{ℓ+2} を保持することを確認
subjectReductionCaseCTest :: Either String Bool
subjectReductionCaseCTest = do
  let ctx     = Extend Empty Lvl
      uEll2   = U (next Univ (next Univ v1))                                  -- U (ℓ + 2)
      redex   = A (L uEll2 (arr v1 (U v2))) type1                             -- (λ(X:U_{ℓ+2}). X -> U_ℓ) U_1
      reduced = normalize redex                                               -- U_1 -> U_ℓ
  check ctx redex   uEll2
  check ctx reduced uEll2
  Right (not (isLeft (check ctx reduced uEll2)))

-- 2. LMax なしでの多変数 Vec 適用テスト:
--    Nat : U 2, Vec : Nat -> U (ℓ1 + 1) のとき Π(n:Nat). Vec (succ n) が
--    chainMax により有限ソート U (ℓ1 + 2) に推論されることを確認
vecPolyNoLMaxTest :: Either String ()
vecPolyNoLMaxTest = do
  let ctx1   = Extend Empty Lvl                                               -- ℓ1 : Lvl
      ctx2   = Extend ctx1 Lvl                                                -- ℓ2 : Lvl
      ctx3   = Extend ctx2 type2                                              -- Nat : U 2
      ctx4   = Extend ctx3 (arr v1 v1)                                        -- succ : Nat -> Nat
      ctx5   = Extend ctx4 (arr v2 (U (next Univ v4)))                        -- Vec : Nat -> U (ℓ1 + 1)
      vconsT = Pi v3 (arr v4 (arr (A v2 v1) (A v2 (A v3 v1))))
      ctx6   = Extend ctx5 vconsT                                             -- vcons
      vecCtx = Extend ctx6 (Pi v4 (A v3 v1))                                  -- g : Π(n : Nat). Vec n
      -- vecCtx 内: g=v1, vcons=v2, Vec=v3, succ=v4, Nat=v5, ℓ2=v6, ℓ1=v7
      cVec   = L v5 (L (A v4 v1) (A v5 (A v6 v2)))                            -- Π(n:Nat). Vec n -> U (ℓ1 + 1)
      fVec   = L v5 (A (A v3 v1) v1)
      -- sPoly を (2, ℓ1 + 1, ℓ1 + 2) でインスタンス化（LMax 不使用）
      sInst      = A (A (A sPoly l2) (next Univ v7)) (next Univ (next Univ v7))
      term       = A (A (A (A (A sInst v5) v3) cVec) fVec) v1
      expectedTy = Pi v5 (A v4 (A v5 v1))                                     -- Π(n : Nat). Vec (succ n)
  check vecCtx term expectedTy
  -- Nat : U 2 と Vec (succ n) : U (ℓ1 + 1) の結合ソートが Uω ではなく有限の U (ℓ1 + 2) になる！
  check vecCtx expectedTy (U (next Univ (next Univ v7)))

-- 3. LMax を削ったことによる正確な表現力境界の確認テスト:
--    独立な ℓ1, ℓ2 の下で A : U ℓ1, B : U ℓ2 の関数型 (A -> B) は Uω に昇格し、
--    いずれの有限宇宙 U ℓ1, U ℓ2 にも入らないが、単一上界 ℓ 上の (A', B' : U ℓ) なら U ℓ に留まる
expressivityBoundaryTest :: Either String Bool
expressivityBoundaryTest = do
  let ctx2 = Extend (Extend (Extend (Extend Empty Lvl) Lvl) (U v2)) (U v2)
      -- ctx2 = (ℓ1 : Lvl, ℓ2 : Lvl, A : U ℓ1, B : U ℓ2) -> B=v1, A=v2, ℓ2=v3, ℓ1=v4
      abTy = arr v2 v1
  check ctx2 abTy omega0
  let notInEll1 = isLeft (check ctx2 abTy (U v4))
      notInEll2 = isLeft (check ctx2 abTy (U v3))

  -- 単一上界 ℓ を共有させた ctx1 = (ℓ : Lvl, A : U ℓ, B : U ℓ) なら A -> B : U ℓ
  let ctx1 = Extend (Extend (Extend Empty Lvl) (U v1)) (U v2)
  check ctx1 (arr v2 v1) (U v3)
  Right (notInEll1 && notInEll2)

main :: IO ()
main = do
  print ("--- LMax-Free Universe Polymorphism (conv is pure ==) ---", ())
  print ("iPolyType : Uω", check Empty iPolyType omega0)
  print ("kPolyType : Uω (2-var without LMax!)", check Empty kPolyType omega0)
  print ("sPolyType : Uω (3-var without LMax!)", check Empty sPolyType omega0)
  print ("iPoly : iPolyType", check Empty iPoly iPolyType)
  print ("kPoly : kPolyType", check Empty kPoly kPolyType)
  print ("sPoly : sPolyType", check Empty sPoly sPolyType)
  print ("skiPoly : iPolyType", check Empty skiPoly iPolyType)
  print ("skiPoly == iPoly (syntactic == on NF!)", conv skiPoly iPoly)
  print ("Subject reduction on incomparable finite pair (U_2 vs U_{ℓ+1})", subjectReductionCaseCTest)
  print ("Multi-variable dependent Vec without LMax", vecPolyNoLMaxTest)
  print ("Expressivity boundary (independent ℓ1, ℓ2 promotes A -> B to Uω)", expressivityBoundaryTest)

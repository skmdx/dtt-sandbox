module Main where

import Control.Applicative ((<|>))
import Data.Either (isLeft)

-- ============================================================================
-- 1. 構文定義（Π型と強Σ型を Quant で統合、射影 π₁/π₂ を Side で統合）
--    Int / Level / Sort / Prop / LMax / UOmega / Lvl すべて不使用
-- ============================================================================

data Axis
  = Var                 -- 束縛変数の軸 (Atom Var = 1,   Shift Var = ↑ : 文脈弱化)
  | Univ                -- 宇宙階層の軸 (Atom Univ = Lvl, Shift Univ = △ : 0生成 / +1シフト)
  deriving (Eq, Show)

data Quant
  = QPi                 -- Π(x : A). B : 依存関数型（ドメイン不変・コドメイン共変）
  | QSigma              -- Σ(x : A). B : 強依存対型（両成分ともに累積共変）
  deriving (Eq, Show)

data Side
  = FstS                -- π₁ : 第1射影
  | SndS                -- π₂ : 第2射影
  deriving (Eq, Show)

data Term
  = Atom Axis           -- 各軸の基底元 (Atom Var = 先頭変数 1, Atom Univ = 有限レベル型 Lvl)
  | U Term              -- 反復宇宙構成子 (U l = U_l, U (U l) = U_{ω+l}, U^(m+1) l = U_{ω·m+l})
  | Q Quant Term Term   -- Q QPi A B = Π(x:A). B,  Q QSigma A B = Σ(x:A). B
  | L Term Term         -- λ(x : A). t : ラムダ抽象
  | A Term Term         -- t u : 関数適用
  | Pair Term Term Term -- Pair B u v = ⟨u, v⟩_{x.B} : コドメイン族 B 注釈付き依存対
  | Proj Side Term      -- Proj FstS p = π₁ p,  Proj SndS p = π₂ p
  | S Term Subst        -- t[s] : 明示的代入
  deriving (Eq, Show)

data Subst
  = Slash Term          -- u/     : 先頭変数の置換（項・レベル共通）
  | Lift Subst          -- ⇑(s)   : 束縛子下への代入の持ち上げ（項・レベル共通）
  | Shift Axis          -- ↑_ax   : Var軸の弱化シフト (↑) または Univ軸のシフト (△)
  deriving (Eq, Show)

-- 基底レベル 0 (= Lvl[△])
lZero :: Term
lZero = S (Atom Univ) (Shift Univ)

isVarSubst :: Subst -> Bool
isVarSubst (Slash _)    = True
isVarSubst (Shift Var)  = True
isVarSubst (Lift s)     = isVarSubst s
isVarSubst (Shift Univ) = False

isSort :: Term -> Bool
isSort (U _) = True
isSort _     = False

-- ============================================================================
-- 2. 簡約規則（βιυ-簡約：ΠとΣの代入分配を Quant 1規則で共有）
-- ============================================================================

upsilonRootStep :: Term -> Maybe (String, Term)
upsilonRootStep term =
  case term of
    -- 1. 文脈代入 (Var軸) の構造分配
    S (A a b) s               | isVarSubst s -> Just ("App",        A (S a s) (S b s))
    S (L tyA a) s             | isVarSubst s -> Just ("Lam",        L (S tyA s) (S a (Lift s)))
    S (Q q tyA tyB) s         | isVarSubst s -> Just ("Quant",      Q q (S tyA s) (S tyB (Lift s)))
    S (Pair tyB u v) s        | isVarSubst s -> Just ("PairSubst",  Pair (S tyB (Lift s)) (S u s) (S v s))
    S (Proj side p) s         | isVarSubst s -> Just ("ProjSubst",  Proj side (S p s))
    S (U a) s                 | isVarSubst s -> Just ("USubst",     U (S a s))
    S (S t (Shift Univ)) s    | isVarSubst s -> Just ("UShiftComm", S (S t s) (Shift Univ))

    -- 2. 唯一の閉基底定数 Atom Univ (= Lvl) 上の文脈代入消去
    S (Atom Univ) s           | isVarSubst s -> Just ("ConstSubst", Atom Univ)

    -- 3. Var軸の境界消去規則
    S (Atom Var) (Slash u)                   -> Just ("FVar",       u)
    S (S t (Shift Var)) (Slash _u)           -> Just ("RVar",       t)
    S (Atom Var) (Lift s)     | isVarSubst s -> Just ("FVarLift",   Atom Var)
    S (S t (Shift Var)) (Lift s)
                              | isVarSubst s -> Just ("RVarLift",   S (S t s) (Shift Var))

    -- 4. Univ軸の +1 シフト (△) の宇宙押し込み: (U x)[△] -> U (x[△])
    S (U a) (Shift Univ)                     -> Just ("UShiftUniv", U (S a (Shift Univ)))

    _ -> Nothing

rootStep :: Term -> Maybe (String, Term)
rootStep term =
  case term of
    A (L _tyA a) b             -> Just ("Beta",    S a (Slash b))
    Proj FstS (Pair _tyB u _v) -> Just ("BetaFst", u)
    Proj SndS (Pair _tyB _u v) -> Just ("BetaSnd", v)
    _                          -> upsilonRootStep term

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
    Q q tyA tyB ->
      case step tyA of
        Just (r, tyA') -> Just (r, Q q tyA' tyB)
        Nothing ->
          case step tyB of
            Just (r, tyB') -> Just (r, Q q tyA tyB')
            Nothing        -> Nothing
    Pair tyB u v ->
      case step tyB of
        Just (r, tyB') -> Just (r, Pair tyB' u v)
        Nothing ->
          case step u of
            Just (r, u') -> Just (r, Pair tyB u' v)
            Nothing ->
              case step v of
                Just (r, v') -> Just (r, Pair tyB u v')
                Nothing      -> Nothing
    Proj side p ->
      case step p of
        Just (r, p') -> Just (r, Proj side p')
        Nothing      -> Nothing
    U a ->
      case step a of
        Just (r, a') -> Just (r, U a')
        Nothing      -> Nothing
    S a s ->
      case step a of
        Just (r, a') -> Just (r, S a' s)
        Nothing      -> Nothing
    Atom _ -> Nothing

-- ============================================================================
-- 3. 正規化・WHNF（射影頭部の展開を含む）・1行同値判定・Π/Σ累積的部分型判定
-- ============================================================================

headStep :: Term -> Maybe Term
headStep t =
  case rootStep t of
    Just (_, t') -> Just t'
    Nothing ->
      case t of
        A a b       -> (\a' -> A a' b) <$> headStep a
        Proj side p -> (\p' -> Proj side p') <$> headStep p
        S a s       -> (\a' -> S a' s) <$> headStep a
        _           -> Nothing

whnf :: Term -> Term
whnf t = maybe t whnf (headStep t)

normalize :: Term -> Term
normalize t =
  case step t of
    Just (_r, t') -> normalize t'
    Nothing       -> t

-- βιυ-同値判定は正規形同士の純粋な構文的等価性 (==) の1行のみ
conv :: Term -> Term -> Bool
conv a b = normalize a == normalize b

peelLvl :: Term -> Maybe Term
peelLvl t
  | t == lZero             = Nothing
  | S t' (Shift Univ) <- t = Just t'
  | otherwise              = Nothing

lvlLeqNorm :: Term -> Term -> Bool
lvlLeqNorm a b
  | isSort a || isSort b || a == Atom Univ || b == Atom Univ = False
  | a == lZero                                   = True
  | (Just a', Just b') <- (peelLvl a, peelLvl b) = lvlLeqNorm a' b'
  | Just b' <- peelLvl b                         = lvlLeqNorm a b'
  | otherwise                                    = a == b

univInnerLeq :: Term -> Term -> Bool
univInnerLeq (U a) (U b) = univInnerLeq a b
univInnerLeq _     (U _) = True
univInnerLeq (U _) _     = False
univInnerLeq l1    l2    = lvlLeqNorm l1 l2

-- Π型はドメイン不変・コドメイン共変、強Σ型は両成分ともに共変（ECC / Rocq 標準）
subTypeNorm :: Term -> Term -> Bool
subTypeNorm t1 t2
  | t1 == t2                                     = True
  | (U a1, U a2) <- (t1, t2)                     = univInnerLeq a1 a2
  | (Q QPi a1 b1, Q QPi a2 b2) <- (t1, t2)       = a1 == a2 && subTypeNorm b1 b2
  | (Q QSigma a1 b1, Q QSigma a2 b2) <- (t1, t2) = subTypeNorm a1 a2 && subTypeNorm b1 b2
  | otherwise                                    = False

subType :: Term -> Term -> Bool
subType a b = subTypeNorm (normalize a) (normalize b)

-- ============================================================================
-- 4. 型検査器（Π/Σ共通ソート推論・強Σ導入/除去・レベル存在型の射影宇宙に対応）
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
    else Left ("Expected a universe sort (U _), but got: " ++ show s')

strengthenNorm :: Term -> Maybe Term
strengthenNorm t =
  let t' = normalize (S t (Slash (Atom Univ)))
  in if normalize (S t' (Shift Var)) == t
       then Just t'
       else Nothing

addConcrete :: Term -> Term -> Maybe Term
addConcrete c t
  | c == lZero           = Just t
  | Just c' <- peelLvl c = (\r -> S r (Shift Univ)) <$> addConcrete c' t
  | otherwise            = Nothing

chainMax :: Term -> Term -> Maybe Term
chainMax a b
  | lvlLeqNorm a b = Just b
  | lvlLeqNorm b a = Just a
  | (Just a', Just b') <- (peelLvl a, peelLvl b) =
      (\m -> S m (Shift Univ)) <$> chainMax a' b'
  | otherwise = addConcrete a b <|> addConcrete b a

nextLimitSort :: Term -> Term
nextLimitSort (U inner@(U _)) = U (nextLimitSort inner)
nextLimitSort (U _)           = U (U lZero)
nextLimitSort s               = s

sortMax :: Term -> Term -> Term
sortMax s1 s2
  | subTypeNorm s1 s2 = s2
  | subTypeNorm s2 s1 = s1
  | (U a1@(U _), U a2@(U _)) <- (s1, s2) = U (sortMax a1 a2)
  | (U l1, U l2) <- (s1, s2) =
      case chainMax l1 l2 of
        Just l  -> U l
        Nothing -> U (U lZero)
  | otherwise = s2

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
      Right (U lZero)

    U a -> do
      tyA <- infer ctx a
      if conv tyA (Atom Univ) || isSort (whnf a)
        then Right (S (U a) (Shift Univ))
        else Left ("U expects a level (Atom Univ) or a universe sort, but got: "
                   ++ show (normalize a) ++ " : " ++ show (normalize tyA))

    -- Π型および強Σ型の共通形成規則:
    -- Σ(ℓ : Lvl). U ℓ のように束縛変数がコドメインのソートに自由出現する場合も自動的に U_ω へ昇格
    Q _q tyA tyB -> do
      s1 <- inferSort ctx tyA
      s2 <- inferSort (Extend ctx tyA) tyB
      let s1n = normalize s1
          s2n = normalize s2
      case strengthenNorm s2n of
        Just s2' -> Right (sortMax s1n s2')
        Nothing  -> Right (sortMax s1n (nextLimitSort s2n))

    L tyA body -> do
      _s1 <- inferSort ctx tyA
      let ctx' = Extend ctx tyA
      tyB <- infer ctx' body
      _s2 <- inferSort ctx' tyB
      Right (Q QPi tyA tyB)

    A fn arg -> do
      tyFn <- infer ctx fn
      case whnf tyFn of
        Q QPi tyA tyB -> do
          tyArg <- infer ctx arg
          if subType tyArg tyA
            then Right (S tyB (Slash arg))
            else Left ("Application type mismatch: expected subtype of "
                       ++ show (normalize tyA)
                       ++ ", but got "
                       ++ show (normalize tyArg))
        other ->
          Left ("Expected a function (Pi type), but got: " ++ show other)

    -- 強Σ導入: Γ ⊢ u : A,  Γ, x : A ⊢ B : s,  Γ ⊢ v : B[u/]  ==>  Γ ⊢ ⟨u, v⟩_{x.B} : Σ(x : A). B
    Pair tyB u v -> do
      tyU <- infer ctx u
      _   <- inferSort ctx tyU
      _   <- inferSort (Extend ctx tyU) tyB
      check ctx v (S tyB (Slash u))
      Right (Q QSigma tyU tyB)

    -- 強Σ除去（第1射影・第2射影）:
    -- Γ ⊢ p : Σ(x : A). B  ==>  Γ ⊢ π₁ p : A  および  Γ ⊢ π₂ p : B[π₁ p /]
    Proj side p -> do
      tyP <- infer ctx p
      case whnf tyP of
        Q QSigma tyA tyB ->
          case side of
            FstS -> Right tyA
            SndS -> Right (S tyB (Slash (Proj FstS p)))
        other ->
          Left ("Expected a dependent pair (Sigma type), but got: " ++ show other)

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
          if conv tyT (Atom Univ) || conv t (Atom Univ)
            then Right (Atom Univ)
            else if isSort (whnf t)
              then Right (S (S t (Shift Univ)) (Shift Univ))
              else Left ("Shift Univ (△) expects Lvl, a level, or a sort, but got: "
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
-- 5. 糖衣構文・宇宙多相コンビネータ・宇宙バンドル（Σ(ℓ:Lvl). U ℓ）・依存カリー化
-- ============================================================================

piT, sigmaT :: Term -> Term -> Term
piT    = Q QPi
sigmaT = Q QSigma

fstP, sndP :: Term -> Term
fstP = Proj FstS
sndP = Proj SndS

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

lvl, l0, l1, l2, l3 :: Term
lvl = Atom Univ
l0  = next Univ lvl
l1  = next Univ l0
l2  = next Univ l1
l3  = next Univ l2

star, type0, type1, type2, type3 :: Term
star  = U l0
type0 = star
type1 = next Univ type0
type2 = next Univ type1
type3 = next Univ type2

omega0, omega1 :: Term
omega0 = U type0
omega1 = next Univ omega0

arr, prod :: Term -> Term -> Term
arr  a b = piT    a (next Var b)
prod a b = sigmaT a (next Var b)

iPolyType, iPoly :: Term
iPolyType = piT lvl (piT (U v1) (piT v1 v2))
iPoly     = L   lvl (L   (U v1) (L   v1 v1))

-- 全有限宇宙を束ねる存在型（宇宙バンドル）と点付き型バンドル (: U_ω)
-- AnyType = Σ(ℓ : Lvl). U ℓ
-- Pointed = Σ(ℓ : Lvl). Σ(A : U ℓ). A
anyType, pointedType :: Term
anyType     = sigmaT lvl (U v1)
pointedType = sigmaT lvl (sigmaT (U v1) v1)

-- 任意のレベル ℓ の点付き型 p : Pointed から値を抽出する多相射影関数
-- extractPoint : Π(p : Pointed). π₁ (π₂ p)  (: U_ω)
-- ここで π₁ (π₂ p) のソートは U (π₁ p) = U (Proj FstS (Atom Var)) となる！
extractPointType, extractPoint :: Term
extractPointType = piT pointedType (fstP (sndP v1))
extractPoint     = L   pointedType (sndP (sndP v1))

-- 宇宙多相・依存カリー化 / アンカリー化:
-- curryPoly : Π(ℓ : Lvl). Π(A : U ℓ). Π(B : A -> U ℓ). Π(C : (Σ(z:A). B z) -> U ℓ).
--             Π(f : Π(p : Σ(z:A). B z). C p). Π(x : A). Π(y : B x). C ⟨x, y⟩_{z. B z}
curryPolyType, curryPoly :: Term
curryPolyType =
  piT lvl                                               -- [1] ℓ : Lvl
    (piT (U v1)                                         -- [2] A : U ℓ
      (piT (arr v1 (U v2))                              -- [3] B : A -> U ℓ
        (piT (arr (sigmaT v2 (A v2 v1)) (U v3))         -- [4] C : (Σ(z:A). B z) -> U ℓ
          (piT (piT (sigmaT v3 (A v3 v1)) (A v2 v1))    -- [5] f : Π(p : Σ(z:A). B z). C p
            (piT v4                                     -- [6] x : A
              (piT (A v4 v1)                            -- [7] y : B x
                (A v4 (Pair (A v6 v1) v2 v1))))))))     -- [8] C ⟨x, y⟩_{z. B z}

curryPoly =
  L lvl
    (L (U v1)
      (L (arr v1 (U v2))
        (L (arr (sigmaT v2 (A v2 v1)) (U v3))
          (L (piT (sigmaT v3 (A v3 v1)) (A v2 v1))
            (L v4
              (L (A v4 v1)
                (A v3 (Pair (A v6 v1) v2 v1))))))))

uncurryPolyType, uncurryPoly :: Term
uncurryPolyType =
  piT lvl                                               -- [1] ℓ : Lvl
    (piT (U v1)                                         -- [2] A : U ℓ
      (piT (arr v1 (U v2))                              -- [3] B : A -> U ℓ
        (piT (arr (sigmaT v2 (A v2 v1)) (U v3))         -- [4] C : (Σ(z:A). B z) -> U ℓ
          (piT (piT v3 (piT (A v3 v1) (A v3 (Pair (A v5 v1) v2 v1)))) -- [5] g
            (piT (sigmaT v4 (A v4 v1))                  -- [6] p : Σ(z:A). B z
              (A v3 (Pair (A v5 v1) (fstP v1) (sndP v1)))))))) -- [7] C ⟨π₁ p, π₂ p⟩_{z. B z}

uncurryPoly =
  L lvl
    (L (U v1)
      (L (arr v1 (U v2))
        (L (arr (sigmaT v2 (A v2 v1)) (U v3))
          (L (piT v3 (piT (A v3 v1) (A v3 (Pair (A v5 v1) v2 v1))))
            (L (sigmaT v4 (A v4 v1))
              (A (A v2 (fstP v1)) (sndP v1)))))))

-- ============================================================================
-- 6. 検証テスト（レベル存在型と U (π₁ p)・両成分共変累積性・主部簡約・カリー化・境界拒否）
-- ============================================================================

-- 1. レベル存在型 AnyType / Pointed と射影計算宇宙 U (π₁ p) のテスト
existentialUniverseTest :: Either String Bool
existentialUniverseTest = do
  check Empty anyType          omega0
  check Empty pointedType      omega0
  check Empty extractPointType omega0
  check Empty extractPoint     extractPointType

  -- 文脈: Nat : U 0, zero : Nat
  let ctx    = Extend (Extend Empty type0) v1
      inner0 = Pair v1 v2 v1
      p0     = Pair (sigmaT (U v1) v1) l0 inner0
      inner2 = Pair v1 type1 type0
      p2     = Pair (sigmaT (U v1) v1) l2 inner2
  check ctx   p0 pointedType
  check Empty p2 pointedType

  -- 同じ extractPoint を異なる宇宙レベルのバンドル p0, p2 の両方に適用できる
  let extracted0 = A extractPoint p0
      extracted2 = A extractPoint p2
  check ctx   extracted0 v2       -- zero : Nat
  check Empty extracted2 type1    -- U 0  : U 1

  -- 抽象変数 p : Pointed の下で U (π₁ p) 自身がソートとして型検査を通ることを確認
  let pCtx = Extend Empty pointedType
  _ <- inferSort pCtx (U (fstP v1))
  check pCtx (next Univ (fstP v1)) lvl

  Right (conv extracted0 v1
         && conv extracted2 type0
         && conv (next Univ (U (fstP v1))) (U (next Univ (fstP v1))))

-- 2. 強Σ型の両成分共変累積性と Pair の主部簡約テスト
sigmaCovarianceAndSRTest :: Either String Bool
sigmaCovarianceAndSRTest = do
  -- ⟨U 0, U 0⟩ の最小型は Σ(_ : U 1). U 1 だが、両成分の共変性により Σ(_ : U 3). U 2 として検査可能
  let pairUU = Pair (next Var type1) type0 type0
  check Empty pairUU (prod type1 type1)
  check Empty pairUU (prod type3 type2)

  -- Pair の第1成分 u が (λ(X:U 2). X) Nat (: U 2) から Nat (: U 0) へ簡約されて
  -- 最小型が Σ(X:U 2). X から Σ(X:U 0). X へ真に縮小しても、主部簡約により元の型 Σ(X:U 2). X を保つ
  let ctx     = Extend (Extend Empty type0) v1     -- Nat : U 0, zero : Nat
      uRedex  = A (L type2 v1) v2                  -- (λ(X : U 2). X) Nat  (簡約前の最小型は U 2)
      pairRed = Pair v1 uRedex v1                  -- ⟨(λX. X) Nat, zero⟩_{X. X}
      expSig  = sigmaT type2 v1                    -- Σ(X : U 2). X
      pairNF  = normalize pairRed                  -- ⟨Nat, zero⟩_{X. X} (最小型は Σ(X : U 0). X)
  check ctx pairRed expSig
  check ctx pairNF  expSig

  -- 射影を介したソート展開 (headStep の Proj 展開): X : π₁ ⟨U 1, U 0⟩ の下で λ(x:X). x : X -> X
  let sortViaProjCtx = Extend Empty (fstP (Pair (next Var type2) type1 type0))
  check sortViaProjCtx (L v1 v1) (arr v1 v1)

  Right (conv (fstP pairRed) v2 && conv (sndP pairRed) v1)

-- 3. 宇宙多相・依存カリー化 / アンカリー化の往復 βιυ-簡約テスト
curryUncurryTest :: Either String Bool
curryUncurryTest = do
  check Empty curryPolyType   omega0
  check Empty curryPoly       curryPolyType
  check Empty uncurryPolyType omega0
  check Empty uncurryPoly     uncurryPolyType

  -- (a) 任意の依存族 C : (ΣA B) -> U ℓ に対する uncurry (curry f) ⟨x, y⟩ == f ⟨x, y⟩
  let ctx1   = Extend Empty lvl
      ctx2   = Extend ctx1 (U v1)
      ctx3   = Extend ctx2 (arr v1 (U v2))
      ctx4   = Extend ctx3 (arr (sigmaT v2 (A v2 v1)) (U v3))
      fTy    = piT (sigmaT v3 (A v3 v1)) (A v2 v1)
      ctx5   = Extend ctx4 fTy
      ctx6   = Extend ctx5 v4
      ctx7   = Extend ctx6 (A v5 v1)
      -- ctx7: y=v1, x=v2, f=v3, C=v4, B=v5, A=v6, ℓ=v7
      pairXY     = Pair (A v6 v1) v2 v1
      curriedF   = A (A (A (A (A curryPoly v7) v6) v5) v4) v3
      roundTrip1 = A (A (A (A (A (A uncurryPoly v7) v6) v5) v4) curriedF) pairXY
      directF    = A v3 pairXY
  check ctx7 roundTrip1 (A v4 pairXY)

  -- (b) C = λp. D (π₁ p) (π₂ p) に対する curry (uncurry g) x y == g x y（η規則なしの純粋 βιυ 同値）
  let dTy    = piT v2 (arr (A v2 v1) (U v4))                        -- in [ℓ,A,B]: Π(x:A). B x -> U ℓ
      dCtx4  = Extend ctx3 dTy                                      -- [ℓ,A,B,D]
      cFromD = L (sigmaT v3 (A v3 v1)) (A (A v2 (fstP v1)) (sndP v1))
      gTy    = piT v3 (piT (A v3 v1) (A (A v3 v2) v1))              -- Π(x:A). Π(y:B x). D x y
      dCtx7  = Extend (Extend (Extend dCtx4 gTy) v4) (A v5 v1)      -- [ℓ,A,B,D,g,x,y]
      cIn7   = S (S (S cFromD (Shift Var)) (Shift Var)) (Shift Var)
      uncurriedG = A (A (A (A (A uncurryPoly v7) v6) v5) cIn7) v3
      roundTrip2 = A (A (A (A (A (A (A curryPoly v7) v6) v5) cIn7) uncurriedG) v2) v1
      directG    = A (A v3 v2) v1
  check dCtx7 roundTrip2 (A (A v4 v2) v1)

  Right (conv roundTrip1 directF && conv roundTrip2 directG)

-- 4. パラドックス防止・無意味な生項 U (...) の型検査拒否テスト
paradoxAndJunkRejectionTest :: Bool
paradoxAndJunkRejectionTest =
  let anyNotFinite   = isLeft (check Empty anyType type3)
      uVarEmptyRej   = isLeft (infer Empty (U v1))
      uTermVarRej    = isLeft (infer (Extend Empty type0) (U v1))
      uSigmaRej      = isLeft (infer Empty (U anyType))
      uPairRej       = isLeft (infer Empty (U (Pair (next Var type1) type0 type0)))
      piDomInvariant = not (subType (arr type1 type0) (arr type2 type0))
                    && not (subType (arr type2 type0) (arr type1 type0))
  in anyNotFinite && uVarEmptyRej && uTermVarRej && uSigmaRej && uPairRej && piDomInvariant

main :: IO ()
main = do
  print ("--- Strong Sigma + 6-Ctor Core Transfinite Universe Polymorphism ---", ())
  print ("iPoly : iPolyType (: U_ω)", (check Empty iPolyType omega0, check Empty iPoly iPolyType))
  print ("AnyType = Σ(ℓ:Lvl). U ℓ : U_ω", check Empty anyType omega0)
  print ("Pointed = Σ(ℓ:Lvl). Σ(A:U ℓ). A : U_ω", check Empty pointedType omega0)
  print ("Existential universe bundle & computed U (π₁ p)", existentialUniverseTest)
  print ("Sigma both-component covariance & Subject Reduction", sigmaCovarianceAndSRTest)
  print ("Universe-polymorphic dependent curry/uncurry roundtrip", curryUncurryTest)
  print ("Paradox & meaningless raw U(...) rejections", paradoxAndJunkRejectionTest)

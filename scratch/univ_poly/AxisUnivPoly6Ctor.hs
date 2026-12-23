module Main where

import Control.Applicative ((<|>))
import Data.Either (isLeft)

-- ============================================================================
-- 1. 構文定義（全6コンストラクタ：単相2軸コア 5個 + 反復宇宙演算子 U のみ）
--    Int / Level / Sort / Prop / LMax / UOmega / Lvl すべて不使用
-- ============================================================================

data Axis
  = Var               -- 束縛変数の軸 (Atom Var = 1,   Shift Var = ↑ : 文脈弱化)
  | Univ              -- 宇宙階層の軸 (Atom Univ = Lvl, Shift Univ = △ : 0生成 / +1シフト)
  deriving (Eq, Show)

data Term
  = Atom Axis         -- 各軸の基底元 (Atom Var = 先頭変数 1, Atom Univ = 有限レベル型 Lvl)
  | U Term            -- 反復宇宙構成子 (U l = U_l, U (U l) = U_{ω+l}, U^(m+1) l = U_{ω·m+l})
  | A Term Term       -- t u : 関数適用（項適用・レベル適用を統一）
  | L Term Term       -- λ(x : A). t : ラムダ抽象（項抽象・レベル抽象を統一）
  | Pi Term Term      -- Π(x : A). B : 依存関数型（Π型・有限多相・超限多相を統一）
  | S Term Subst      -- t[s] : 明示的代入
  deriving (Eq, Show)

data Subst
  = Slash Term        -- u/     : 先頭変数の置換（項・レベル共通）
  | Lift Subst        -- ⇑(s)   : 束縛子下への代入の持ち上げ（項・レベル共通）
  | Shift Axis        -- ↑_ax   : Var軸の弱化シフト (↑) または Univ軸のシフト (△)
  deriving (Eq, Show)

-- 基底レベル 0 (= Lvl[△])
lZero :: Term
lZero = S (Atom Univ) (Shift Univ)

isVarSubst :: Subst -> Bool
isVarSubst (Slash _)    = True
isVarSubst (Shift Var)  = True
isVarSubst (Lift s)     = isVarSubst s
isVarSubst (Shift Univ) = False

-- すべてのソート（有限・多相・超限 ω^2）は単一の頭部 U _ を持つ
isSort :: Term -> Bool
isSort (U _) = True
isSort _     = False

-- ============================================================================
-- 2. 簡約規則（βυ-簡約：全11規則、(U x)[△] -> U (x[△]) は (ω+α)+1 = ω+(α+1) に対応）
-- ============================================================================

upsilonRootStep :: Term -> Maybe (String, Term)
upsilonRootStep term =
  case term of
    -- 1. 文脈代入 (Var軸) の構造分配
    S (A a b) s               | isVarSubst s -> Just ("App",        A (S a s) (S b s))
    S (L tyA a) s             | isVarSubst s -> Just ("Lam",        L (S tyA s) (S a (Lift s)))
    S (Pi tyA tyB) s          | isVarSubst s -> Just ("Pi",         Pi (S tyA s) (S tyB (Lift s)))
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
-- 3. 正規化・1行の構文的同値判定・Int 不使用の ω^2 辞書式累積順序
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

-- βυ-同値判定は正規形同士の純粋な構文的等価性 (==) の1行のみ
conv :: Term -> Term -> Bool
conv a b = normalize a == normalize b

-- 正規レベル項から +1 シフト (Shift Univ) を1段剥がす（基底レベル lZero = Lvl[△] は剥がさない）
peelLvl :: Term -> Maybe Term
peelLvl t
  | t == lZero             = Nothing
  | S t' (Shift Univ) <- t = Just t'
  | otherwise              = Nothing

-- 正規レベル鎖（lZero[△]^j または 中立項 e[△]^k）間の順序判定 (l1 <= l2)
lvlLeqNorm :: Term -> Term -> Bool
lvlLeqNorm a b
  | isSort a || isSort b || a == Atom Univ || b == Atom Univ = False
  | a == lZero                                   = True
  | (Just a', Just b') <- (peelLvl a, peelLvl b) = lvlLeqNorm a' b'
  | Just b' <- peelLvl b                         = lvlLeqNorm a b'
  | otherwise                                    = a == b

-- 反復宇宙 U^(m+1) l (= U_{ω·m + l}) の内部辞書式順序 (m1, l1) <=_lex (m2, l2)
univInnerLeq :: Term -> Term -> Bool
univInnerLeq (U a) (U b) = univInnerLeq a b
univInnerLeq _     (U _) = True
univInnerLeq (U _) _     = False
univInnerLeq l1    l2    = lvlLeqNorm l1 l2

subTypeNorm :: Term -> Term -> Bool
subTypeNorm t1 t2
  | t1 == t2                         = True
  | (U a1, U a2) <- (t1, t2)         = univInnerLeq a1 a2
  | (Pi a1 b1, Pi a2 b2) <- (t1, t2) = a1 == a2 && subTypeNorm b1 b2
  | otherwise                        = False

subType :: Term -> Term -> Bool
subType a b = subTypeNorm (normalize a) (normalize b)

-- ============================================================================
-- 4. 型検査器（全6コンストラクタ・ω^2 超限累積宇宙多相の最小型推論）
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

-- Int 不使用のスコープ強化: 閉定数 Atom Univ の置換と再弱化の往復で #1 の自由出現を判定・強化
strengthenNorm :: Term -> Maybe Term
strengthenNorm t =
  let t' = normalize (S t (Slash (Atom Univ)))
  in if normalize (S t' (Shift Var)) == t
       then Just t'
       else Nothing

-- 具体的レベル lZero[△]^m のオフセット m を項 t に加算して t[△]^m を作る（Int 不使用）
addConcrete :: Term -> Term -> Maybe Term
addConcrete c t
  | c == lZero           = Just t
  | Just c' <- peelLvl c = (\r -> S r (Shift Univ)) <$> addConcrete c' t
  | otherwise            = Nothing

-- 単一ティア内のレベル最小上界
chainMax :: Term -> Term -> Maybe Term
chainMax a b
  | lvlLeqNorm a b = Just b
  | lvlLeqNorm b a = Just a
  | (Just a', Just b') <- (peelLvl a, peelLvl b) =
      (\m -> S m (Shift Univ)) <$> chainMax a' b'
  | otherwise = addConcrete a b <|> addConcrete b a

-- ソート U^(m+1) l (= U_{ω·m + l}) の1段上の極限宇宙 U^(m+2) lZero (= U_{ω·(m+1)})
nextLimitSort :: Term -> Term
nextLimitSort (U inner@(U _)) = U (nextLimitSort inner)
nextLimitSort (U _)           = U (U lZero)
nextLimitSort s               = s

-- 超限ソート半順序 (S_{<ω^2}, ≼) における正確な最小上界 s1 ∨_S s2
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
    -- 先頭変数: Γ, x : A ⊢ 1 : A[↑]
    Atom Var ->
      case ctx of
        Extend _prev tyA -> Right (S tyA (Shift Var))
        Empty            -> Left "Unbound variable: Atom Var (1) in empty context"

    -- 有限レベル型基底: ⊢ Lvl : U 0  (Atom Univ = Lvl, lZero = Lvl[△] = 0)
    Atom Univ ->
      Right (U lZero)

    -- 反復宇宙の形成と一様な宇宙公理 (⊢ S : S[△]):
    -- 1. a : Lvl のとき U a (= U_a) : (U a)[△]
    -- 2. a が整形式ソート (whnf a = U _) のとき U a (= U_{ω + ord(a)}) : (U a)[△]
    U a -> do
      tyA <- infer ctx a
      if conv tyA (Atom Univ) || isSort (whnf a)
        then Right (S (U a) (Shift Univ))
        else Left ("U expects a level (Atom Univ) or a universe sort, but got: "
                   ++ show (normalize a) ++ " : " ++ show (normalize tyA))

    -- Π型の形成（単相・依存型・有限多相・超限 ω^2 多相を単一規則で統合）
    Pi tyA tyB -> do
      s1 <- inferSort ctx tyA
      s2 <- inferSort (Extend ctx tyA) tyB
      let s1n = normalize s1
          s2n = normalize s2
      case strengthenNorm s2n of
        Just s2' -> Right (sortMax s1n s2')
        Nothing  -> Right (sortMax s1n (nextLimitSort s2n))

    -- λ抽象
    L tyA body -> do
      _s1 <- inferSort ctx tyA
      let ctx' = Extend ctx tyA
      tyB <- infer ctx' body
      _s2 <- inferSort ctx' tyB
      Right (Pi tyA tyB)

    -- 関数適用（累積性 A' ≼ A 対応）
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

    -- 明示的代入項 t[s] の型推論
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

        -- Univ軸シフト (△):
        -- 1. t ≡ Lvl (Atom Univ) のとき Lvl[△] (= 0) : Lvl
        -- 2. t : Lvl のとき t[△] (= t + 1) : Lvl
        -- 3. t がソートのとき t[△] : t[△][△]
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
-- 5. 糖衣構文・有限多相および超限 (ω + ℓ) 多相コンビネータ定義
-- ============================================================================

next :: Axis -> Term -> Term
next ax t = S t (Shift ax)

-- 変数チェーン: 1, 1[↑], 1[↑][↑], ...
v1, v2, v3, v4, v5, v6, v7 :: Term
v1 = Atom Var
v2 = next Var v1
v3 = next Var v2
v4 = next Var v3
v5 = next Var v4
v6 = next Var v5
v7 = next Var v6

-- レベル型とレベルチェーン: lvl = Atom Univ, l0 = lvl[△], l1 = l0[△], ...
lvl, l0, l1, l2, l3 :: Term
lvl = Atom Univ
l0  = next Univ lvl
l1  = next Univ l0
l2  = next Univ l1
l3  = next Univ l2

-- 有限宇宙チェーン: U 0, U 1, U 2, U 3
star, type0, type1, type2, type3 :: Term
star  = U l0
type0 = star
type1 = next Univ type0
type2 = next Univ type1
type3 = next Univ type2

-- 超限宇宙チェーン:
-- omega0 = U (U 0) (= U_ω),  omega1 = (U (U 0))[△] ≡ U (U 1) (= U_{ω+1}),
-- omega2_0 = U (U (U 0)) (= U_{ω·2})
omega0, omega1, omega2_0 :: Term
omega0   = U type0
omega1   = next Univ omega0
omega2_0 = U omega0

arr :: Term -> Term -> Term
arr a b = Pi a (next Var b)

-- 有限宇宙多相コンビネータ I, K, S (: U_ω = U (U 0))
iPolyType, iPoly :: Term
iPolyType = Pi lvl (Pi (U v1) (Pi v1 v2))
iPoly     = L  lvl (L  (U v1) (L  v1 v1))

kPolyType, kPoly :: Term
kPolyType =
  Pi lvl
    (Pi lvl
      (Pi (U v2)
        (Pi (arr v1 (U v2))
          (Pi v2
            (Pi (A v2 v1)
              v4)))))

kPoly =
  L lvl
    (L lvl
      (L (U v2)
        (L (arr v1 (U v2))
          (L v2
            (L (A v2 v1)
              v2)))))

sPolyType, sPoly :: Term
sPolyType =
  Pi lvl
    (Pi lvl
      (Pi lvl
        (Pi (U v3)
          (Pi (arr v1 (U v3))
            (Pi (Pi v2 (arr (A v2 v1) (U v4)))
              (Pi (Pi v3 (Pi (A v3 v1) (A (A v3 v2) v1)))
                (Pi (Pi v4 (A v4 v1))
                  (Pi v5
                    (A (A v4 v1) (A v2 v1))))))))))

sPoly =
  L lvl
    (L lvl
      (L lvl
        (L (U v3)
          (L (arr v1 (U v3))
            (L (Pi v2 (arr (A v2 v1) (U v4)))
              (L (Pi v3 (Pi (A v3 v1) (A (A v3 v2) v1)))
                (L (Pi v4 (A v4 v1))
                  (L v5
                    (A (A v3 v1) (A v2 v1))))))))))

skiPoly :: Term
skiPoly =
  L lvl
    (L (U v1)
      (L v1
        (let bFam = L v2 v3
             cFam = L v2 (L v3 v4)
             fArg = A (A (A (A kPoly v3) v3) v2) bFam
             gArg = A (A iPoly v3) v2
         in A (A (A (A (A (A (A (A (A sPoly v3) v3) v3) v2) bFam) cFam) fArg) gArg) v1)))

-- 超限 (ω + ℓ) レベル多相恒等関数 (: U_{ω·2} = U (U (U 0)))
-- iTransType = Π(ℓ : Lvl). Π(P : U (U ℓ)). Π(p : P). P
iTransType, iTrans :: Term
iTransType = Pi lvl (Pi (U (U v1)) (Pi v1 v2))
iTrans     = L  lvl (L  (U (U v1)) (L  v1 v1))

-- ============================================================================
-- 6. 検証テスト（既存多相テスト + 主部簡約 + 超限 ω·2 多相 + パラドックス拒否）
-- ============================================================================

subjectReductionTests :: Either String Bool
subjectReductionTests = do
  -- (a) 比較不能な有限ペア (U_2 vs U_{ℓ+1}) の最小上界 U_{ℓ+2} による主部簡約
  let ctx     = Extend Empty lvl
      uEll2   = U (next Univ (next Univ v1))
      redex1  = A (L uEll2 (arr v1 (U v2))) type1
      norm1   = normalize redex1
  check ctx redex1 uEll2
  check ctx norm1  uEll2

  -- (b) Lvl (= Atom Univ) へ簡約される β-redex への Shift Univ 適用:
  --     ((λ(X : U 0). X) Lvl)[△]  : Lvl  --->  Lvl[△] (= l0) : Lvl
  let redex2 = next Univ (A (L type0 v1) lvl)
      norm2  = normalize redex2
  check Empty redex2 lvl
  check Empty norm2  lvl

  -- (c) Cantor 順序数結合律: (U (U 0))[△] ≡ U (U 1)
  let omegaShiftEq = conv omega1 (U type1)

  Right (norm2 == l0 && omegaShiftEq)

vecPoly6CtorTest :: Either String ()
vecPoly6CtorTest = do
  let ctx1   = Extend Empty lvl                                               -- ℓ1 : Lvl
      ctx2   = Extend ctx1 lvl                                                -- ℓ2 : Lvl
      ctx3   = Extend ctx2 type2                                              -- Nat : U 2
      ctx4   = Extend ctx3 (arr v1 v1)                                        -- succ : Nat -> Nat
      ctx5   = Extend ctx4 (arr v2 (U (next Univ v4)))                        -- Vec : Nat -> U (ℓ1 + 1)
      vconsT = Pi v3 (arr v4 (arr (A v2 v1) (A v2 (A v3 v1))))
      ctx6   = Extend ctx5 vconsT                                             -- vcons
      vecCtx = Extend ctx6 (Pi v4 (A v3 v1))                                  -- g : Π(n : Nat). Vec n
      cVec   = L v5 (L (A v4 v1) (A v5 (A v6 v2)))
      fVec   = L v5 (A (A v3 v1) v1)
      sInst      = A (A (A sPoly l2) (next Univ v7)) (next Univ (next Univ v7))
      term       = A (A (A (A (A sInst v5) v3) cVec) fVec) v1
      expectedTy = Pi v5 (A v4 (A v5 v1))
  check vecCtx term expectedTy
  check vecCtx expectedTy (U (next Univ (next Univ v7)))

-- 反復 U によって新たに可能になった超限 (ω + ℓ) レベル多相テスト
transfinitePolyTest :: Either String Bool
transfinitePolyTest = do
  -- 1. iTransType は U_{ω·2} (= U (U (U 0))) に属する
  check Empty iTransType omega2_0
  check Empty iTrans     iTransType

  -- 2. ℓ := 0 で実体化して U_ω 内の iPoly (: iPolyType : U (U 0)) に適用
  let appAtOmega0 = A (A (A iTrans l0) iPolyType) iPoly
  check Empty appAtOmega0 iPolyType

  -- 3. ℓ := 1 で実体化して U_{ω+1} 内の単相超限恒等関数 (: Π(P:U_ω). P -> P : U (U 1)) に適用
  let iOmega0Type = Pi omega0 (Pi v1 v2)
      iOmega0     = L  omega0 (L  v1 v1)
      appAtOmega1 = A (A (A iTrans l1) iOmega0Type) iOmega0
  check Empty appAtOmega1 iOmega0Type

  -- 4. 超限階層上でのレベルシフト多相自己適用: λℓ. iTrans (ℓ+1) (Π(P:U(U ℓ)). P->P) (iTrans ℓ)
  let instTransAtEll = Pi (U (U v1)) (Pi v1 v2)
      iTransSelf     = L lvl (A (A (A iTrans (next Univ v1)) instTransAtEll) (A iTrans v1))
  check Empty iTransSelf iTransType

  Right (conv appAtOmega0 iPoly
         && conv appAtOmega1 iOmega0
         && conv iTransSelf iTrans)

paradoxAndBoundaryRejectionTest :: Bool
paradoxAndBoundaryRejectionTest =
  let monoId0      = A iPoly l0
      monoId0Ty    = Pi type0 (Pi v1 v2)
      -- (a) U Lvl (ソートでもレベルでもない Lvl への U 適用) は拒否される
      noULvl       = isLeft (infer Empty (U lvl))
      -- (b) U iPolyType (ソートではない Π型への U 適用) は拒否される
      noUPi        = isLeft (infer Empty (U iPolyType))
      -- (c) Lvl 自身をレベル引数 ℓ : Lvl に渡す自己適用 (iPoly Lvl) は拒否される (Lvl : U 0 /= Lvl)
      noLvlAsLvl   = isLeft (infer Empty (A iPoly lvl))
      -- (d) 超限多相型 iTransType (: U_{ω·2}) は U_{ω+1} には入らない
      notInOmega1  = isLeft (check Empty iTransType omega1)
      -- (e) 自由型変数 X : U 0 に対する X[△] は拒否される
      noVarUShift  = isLeft (infer (Extend Empty type0) (next Univ v1))
      -- (f) 同レベル l0 での単相自己適用は拒否される
      noSameSelf   = isLeft (infer Empty (A (A monoId0 monoId0Ty) monoId0))
  in noULvl && noUPi && noLvlAsLvl && notInOmega1 && noVarUShift && noSameSelf

main :: IO ()
main = do
  print ("--- 6-Constructor Transfinite Universe Polymorphism ---", ())
  print ("iPolyType : U (U 0) [= U_ω]", check Empty iPolyType omega0)
  print ("kPolyType : U (U 0) [= U_ω]", check Empty kPolyType omega0)
  print ("sPolyType : U (U 0) [= U_ω]", check Empty sPolyType omega0)
  print ("iPoly : iPolyType", check Empty iPoly iPolyType)
  print ("kPoly : kPolyType", check Empty kPoly kPolyType)
  print ("sPoly : sPolyType", check Empty sPoly sPolyType)
  print ("skiPoly : iPolyType", check Empty skiPoly iPolyType)
  print ("skiPoly == iPoly (pure ==)", conv skiPoly iPoly)
  print ("Subject reduction & ordinal associativity", subjectReductionTests)
  print ("Multi-variable dependent Vec", vecPoly6CtorTest)
  print ("Transfinite (ω + ℓ) polymorphism in U_{ω·2}", transfinitePolyTest)
  print ("Paradox & boundary rejections", paradoxAndBoundaryRejectionTest)

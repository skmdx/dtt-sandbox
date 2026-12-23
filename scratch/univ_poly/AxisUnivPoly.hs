module Main where

import Control.Applicative ((<|>))
import Data.Either (isLeft)

-- ============================================================================
-- 1. 構文定義（Int / Level / Sort 不使用、2軸 Axis と明示的代入による宇宙多相）
-- ============================================================================

data Axis
  = Var               -- 束縛変数の軸 (Atom Var = 1,  Shift Var = ↑ : 文脈弱化)
  | Univ              -- 宇宙階層の軸 (Atom Univ = 0, Shift Univ = △ : レベル/宇宙 +1)
  deriving (Eq, Show)

data Term
  = Atom Axis         -- 各軸の基底元 (Atom Var = 先頭変数 1, Atom Univ = 基底レベル 0)
  | Lvl               -- 有限宇宙レベルの型 (Lvl : U 0)
  | LMax Term Term    -- 宇宙レベルの上限 (l1 ⊔ l2 : Lvl)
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

-- 文脈（Var軸）に作用する代入かどうかの判定
isVarSubst :: Subst -> Bool
isVarSubst (Slash _)    = True
isVarSubst (Shift Var)  = True
isVarSubst (Lift s)     = isVarSubst s
isVarSubst (Shift Univ) = False

-- 自由変数を含まない閉じた基底定数の判定
isClosedConst :: Term -> Bool
isClosedConst (Atom Univ) = True
isClosedConst Lvl         = True
isClosedConst UOmega      = True
isClosedConst _           = False

-- 超限宇宙チェーン Uω[△]^k (Uω, Uω[△], Uω[△][△], ...) の判定
isOmegaSort :: Term -> Bool
isOmegaSort UOmega             = True
isOmegaSort (S t (Shift Univ)) = isOmegaSort t
isOmegaSort _                  = False

-- カノニカルなソート（宇宙 U l または超限宇宙 Uω[△]^k）の判定
isSort :: Term -> Bool
isSort (U _) = True
isSort t     = isOmegaSort t

-- ============================================================================
-- 2. 簡約規則（βυ-簡約：未型付け項上でも強正規化可能かつ合流性を持つ）
-- ============================================================================

upsilonRootStep :: Term -> Maybe (String, Term)
upsilonRootStep term =
  case term of
    -- 1. 文脈代入 (Var軸) の構造分配（項・レベル・宇宙すべてに一様に分配）
    S (A a b) s               | isVarSubst s -> Just ("App",        A (S a s) (S b s))
    S (L tyA a) s             | isVarSubst s -> Just ("Lam",        L (S tyA s) (S a (Lift s)))
    S (Pi tyA tyB) s          | isVarSubst s -> Just ("Pi",         Pi (S tyA s) (S tyB (Lift s)))
    S (LMax a b) s            | isVarSubst s -> Just ("LMaxSubst",  LMax (S a s) (S b s))
    S (U l) s                 | isVarSubst s -> Just ("USubst",     U (S l s))
    S (S t (Shift Univ)) s    | isVarSubst s -> Just ("UShiftComm", S (S t s) (Shift Univ))

    -- 2. 閉じた基底定数上の文脈代入消去 (0[s] -> 0, Lvl[s] -> Lvl, Uω[s] -> Uω)
    S c s | isClosedConst c && isVarSubst s  -> Just ("ConstSubst", c)

    -- 3. Var軸の境界消去規則（項変数・レベル変数で完全共有）
    S (Atom Var) (Slash u)                   -> Just ("FVar",       u)
    S (S t (Shift Var)) (Slash _u)           -> Just ("RVar",       t)
    S (Atom Var) (Lift s)     | isVarSubst s -> Just ("FVarLift",   Atom Var)
    S (S t (Shift Var)) (Lift s)
                              | isVarSubst s -> Just ("RVarLift",   S (S t s) (Shift Var))

    -- 4. Univ軸の +1 シフト (△) の準同型分配
    S (U l) (Shift Univ)                     -> Just ("UShiftUniv", U (S l (Shift Univ)))
    S (LMax a b) (Shift Univ)                -> Just ("LMaxUShift", LMax (S a (Shift Univ)) (S b (Shift Univ)))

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
    LMax a b ->
      case step a of
        Just (r, a') -> Just (r, LMax a' b)
        Nothing ->
          case step b of
            Just (r, b') -> Just (r, LMax a b')
            Nothing      -> Nothing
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
-- 3. 正規化・Int 不使用のレベル半束決定手続き・同値判定・累積的部分型判定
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

-- 正規形において頭部が固有のレベル構成子（0, l[△], l1 ⊔ l2）であるかの判定
isLevelCtor :: Term -> Bool
isLevelCtor (Atom Univ)        = True
isLevelCtor (LMax _ _)         = True
isLevelCtor (S t (Shift Univ)) = not (isOmegaSort t)
isLevelCtor _                  = False

-- 原子レベル鎖（0[△]^k または 中立項 e[△]^k）間の順序判定 (a <= b)
-- Int を一切使わず、両辺からの Shift Univ 同時剥離と右辺剥離のみで完全決定する
atomLeq :: Term -> Term -> Bool
atomLeq a b
  | isOmegaSort a || isOmegaSort b                   = False
  | a == Atom Univ                                   = True
  | (S a' (Shift Univ), S b' (Shift Univ)) <- (a, b) = atomLeq a' b'
  | S b' (Shift Univ) <- b                           = atomLeq a b'
  | S _  (Shift Univ) <- a                           = False
  | b == Atom Univ                                   = False
  | otherwise                                        = eqNorm a b

-- 自由有界上限半束 (0, _[△], ⊔) 上のレベル順序判定 (l1 <= l2)
-- 正規化により △ は ⊔ の内側へ分配済みであるため、左辺非 LMax 項はすべて join-prime な原子鎖となる
lvlLeq :: Term -> Term -> Bool
lvlLeq (LMax a1 a2) b            = lvlLeq a1 b && lvlLeq a2 b
lvlLeq a            (LMax b1 b2) = lvlLeq a b1 || lvlLeq a b2
lvlLeq a            b            = atomLeq a b

lvlEq :: Term -> Term -> Bool
lvlEq a b = lvlLeq a b && lvlLeq b a

-- 正規形同士の同値判定（レベル半束の結合・交換・冪等・吸収律を内包）
eqNorm :: Term -> Term -> Bool
eqNorm t1 t2
  | isOmegaSort t1 || isOmegaSort t2 = t1 == t2
  | isLevelCtor t1 || isLevelCtor t2 = lvlEq t1 t2
  | otherwise =
      case (t1, t2) of
        (Atom ax1, Atom ax2)                 -> ax1 == ax2
        (Lvl, Lvl)                           -> True
        (U l1, U l2)                         -> lvlEq l1 l2
        (A f1 u1, A f2 u2)                   -> eqNorm f1 f2 && eqNorm u1 u2
        (L a1 b1, L a2 b2)                   -> eqNorm a1 a2 && eqNorm b1 b2
        (Pi a1 b1, Pi a2 b2)                 -> eqNorm a1 a2 && eqNorm b1 b2
        (S a1 (Shift Var), S a2 (Shift Var)) -> eqNorm a1 a2
        _                                    -> False

-- βυ + レベル半束同値判定
conv :: Term -> Term -> Bool
conv a b = eqNorm (normalize a) (normalize b)

-- 正規形同士に対する累積的部分型判定 (T1 ≼ T2)
-- 1. 同値からの反射: eqNorm T1 T2 ==> T1 ≼ T2
-- 2. 有限・多相宇宙間の累積性: l1 <= l2 ==> U l1 ≼ U l2
-- 3. 有限宇宙から超限宇宙への累積性: U l1 ≼ Uω[△]^k
-- 4. 超限宇宙間の累積性: T1 ≼ T2' ==> T1 ≼ T2'[△]
-- 5. Π型の累積性（ドメイン不変・コドメイン共変）:
--    eqNorm A1 A2 && B1 ≼ B2 ==> Π(x : A1). B1 ≼ Π(x : A2). B2
subTypeNorm :: Term -> Term -> Bool
subTypeNorm t1 t2
  | eqNorm t1 t2 = True
  | (U l1, U l2) <- (t1, t2) = lvlLeq l1 l2
  | U _ <- t1, isOmegaSort t2 = True
  | isOmegaSort t1, S t2' (Shift Univ) <- t2, isOmegaSort t2' = subTypeNorm t1 t2'
  | (Pi a1 b1, Pi a2 b2) <- (t1, t2) = eqNorm a1 a2 && subTypeNorm b1 b2
  | otherwise = False

subType :: Term -> Term -> Bool
subType a b = subTypeNorm (normalize a) (normalize b)

-- ============================================================================
-- 4. 型検査器（Int を一切使用しない累積的宇宙多相の最小型推論）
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

-- Int カウンタを一切使わない明示的代入ベースのスコープ強化 (Strengthening):
-- 正規形 t (in Γ, x : A) 内に先頭変数 #1 が自由出現しない場合のみ、外側変数を1段アンシフトした t' (in Γ) を返す
strengthenNorm :: Term -> Maybe Term
strengthenNorm t =
  let t' = normalize (S t (Slash UOmega))
  in if normalize (S t' (Shift Var)) == t
       then Just t'
       else Nothing

-- 正規形ソート同士の上限 (max)
sortMax :: Term -> Term -> Term
sortMax s1 s2
  | subTypeNorm s1 s2    = s2
  | subTypeNorm s2 s1    = s1
  | (U l1, U l2) <- (s1, s2) = U (LMax l1 l2)
  | otherwise            = s2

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

    -- 基底レベル: ⊢ 0 : Lvl
    Atom Univ ->
      Right Lvl

    -- レベル型自身は最小宇宙 U 0 に属する（累積性により任意の宇宙の型引数にも渡せる）
    Lvl ->
      Right (U (Atom Univ))

    -- レベル上限: Γ ⊢ a : Lvl,  Γ ⊢ b : Lvl  ==>  Γ ⊢ a ⊔ b : Lvl
    LMax a b -> do
      check ctx a Lvl
      check ctx b Lvl
      Right Lvl

    -- レベル付き宇宙の公理: Γ ⊢ l : Lvl  ==>  Γ ⊢ U l : (U l)[△]  (≡ U (l[△]))
    U l -> do
      check ctx l Lvl
      Right (U (S l (Shift Univ)))

    -- 超限宇宙の公理: ⊢ Uω : Uω[△]
    UOmega ->
      Right (S UOmega (Shift Univ))

    -- Π型の形成（単相・依存型・多変数宇宙多相・高階多相を単一規則で統合）:
    -- コドメインのソート s2 に束縛変数が残らない場合は max(s1, strengthen(s2))、
    -- レベル変数が s2 に自由出現する場合（∀ℓ:Lvl. ... U ℓ ...）は max(s1, Uω) へ昇格
    Pi tyA tyB -> do
      s1 <- inferSort ctx tyA
      s2 <- inferSort (Extend ctx tyA) tyB
      let s1n = normalize s1
          s2n = normalize s2
      case strengthenNorm s2n of
        Just s2' -> Right (sortMax s1n s2')
        Nothing  -> Right (sortMax s1n UOmega)

    -- λ抽象（項抽象 λ(x:A). t とレベル抽象 λ(ℓ:Lvl). t を統一）
    L tyA body -> do
      _s1 <- inferSort ctx tyA
      let ctx' = Extend ctx tyA
      tyB <- infer ctx' body
      _s2 <- inferSort ctx' tyB
      Right (Pi tyA tyB)

    -- 関数適用（項適用・レベルインスタンス化・累積性 A' ≼ A を統一）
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
        -- 文脈弱化: Γ ⊢ t : T  ==>  Γ, B ⊢ t[↑] : T[↑]
        Shift Var ->
          case ctx of
            Extend prev _tyB -> do
              tyT <- infer prev t
              Right (S tyT (Shift Var))
            Empty ->
              Left "Shift Var (↑) cannot be applied in an empty context"

        -- 置換: Γ ⊢ u : A,  Γ ⊢ A : s,  Γ, x : A ⊢ t : T  ==>  Γ ⊢ t[u/] : T[u/]
        Slash u -> do
          tyU <- infer ctx u
          _   <- inferSort ctx tyU
          tyT <- infer (Extend ctx tyU) t
          Right (S tyT (Slash u))

        -- 宇宙軸の +1 シフト (△):
        -- 1. t : Lvl のとき t[△] : Lvl (レベルの +1)
        -- 2. t がソート（U l または Uω[△]^k）のとき t[△] : t[△][△] (宇宙の +1 と公理)
        Shift Univ -> do
          tyT <- infer ctx t
          if conv tyT Lvl
            then Right Lvl
            else if isSort (whnf t)
              then Right (S (S t (Shift Univ)) (Shift Univ))
              else Left ("Shift Univ (△) expects a level (Lvl) or universe sort, but got: "
                         ++ show (normalize t) ++ " : " ++ show (normalize tyT))

        -- 持ち上げ: 文脈整合性を検査した上で υ-簡約により1段押し下げて推論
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
-- 5. 共通シフト next による変数・レベル・宇宙・宇宙多相コンビネータ定義
-- ============================================================================

next :: Axis -> Term -> Term
next ax t = S t (Shift ax)

-- 束縛変数チェーン (Var軸): 1, 1[↑], 1[↑][↑], ...
v1, v2, v3, v4, v5, v6, v7 :: Term
v1 = Atom Var
v2 = next Var v1
v3 = next Var v2
v4 = next Var v3
v5 = next Var v4
v6 = next Var v5
v7 = next Var v6

-- 具体的な有限レベルチェーン (Univ軸): 0, 0[△], 0[△][△], ...
l0, l1, l2, l3 :: Term
l0 = Atom Univ
l1 = next Univ l0
l2 = next Univ l1
l3 = next Univ l2

-- 具体的な有限宇宙チェーン: U 0, (U 0)[△] ≡ U (0[△]), ...
star, type0, type1, type2, type3 :: Term
star  = U l0
type0 = star
type1 = next Univ type0
type2 = next Univ type1
type3 = next Univ type2

-- 超限宇宙チェーン: Uω, Uω[△], Uω[△][△]
omega0, omega1, omega2 :: Term
omega0 = UOmega
omega1 = next Univ omega0
omega2 = next Univ omega1

-- 非依存関数型 A -> B は Π(_ : A). B[↑] の糖衣構文
arr :: Term -> Term -> Term
arr a b = Pi a (next Var b)

-- 宇宙多相 I コンビネータ
-- iPolyType = Π(ℓ : Lvl). Π(A : U ℓ). Π(x : A). A  : Uω
-- iPoly     = λ(ℓ : Lvl). λ(A : U ℓ). λ(x : A). x
iPolyType, iPoly :: Term
iPolyType = Pi Lvl (Pi (U v1) (Pi v1 v2))
iPoly     = L  Lvl (L  (U v1) (L  v1 v1))

-- 2変数宇宙多相 依存 K コンビネータ（A と B x が独立した宇宙レベル ℓ1, ℓ2 に属せる）
-- kPolyType = Π(ℓ1 : Lvl). Π(ℓ2 : Lvl). Π(A : U ℓ1). Π(B : A -> U ℓ2). Π(x : A). Π(y : B x). A  : Uω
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

-- 3変数宇宙多相 依存 S コンビネータ（A, B, C がそれぞれ独立した宇宙レベル ℓ1, ℓ2, ℓ3 に属せる）
-- sPolyType = Π(ℓ1 : Lvl). Π(ℓ2 : Lvl). Π(ℓ3 : Lvl).
--             Π(A : U ℓ1). Π(B : A -> U ℓ2). Π(C : Π(x : A). B x -> U ℓ3).
--             Π(f : Π(x : A). Π(y : B x). C x y).
--             Π(g : Π(x : A). B x).
--             Π(x : A). C x (g x)  : Uω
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

-- 宇宙多相 SKI = I: 任意の宇宙レベル ℓ 上で sPoly, kPoly, iPoly を合成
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
-- 6. 動作確認テスト（多相自己適用・異レベル Vec・高階 Uω・パラドックス防止）
-- ============================================================================

-- 1. 多相レベル ℓ の下で iPoly (ℓ[△]) を iPoly ℓ 自身に自己適用するテスト
polySelfAppTest :: Either String Bool
polySelfAppTest = do
  -- λ(ℓ : Lvl). iPoly (ℓ[△]) (Π(A : U ℓ). Π(x : A). A) (iPoly ℓ)
  let instTyAtEll = Pi (U v1) (Pi v1 v2)
      iPolySelf   = L Lvl (A (A (A iPoly (next Univ v1)) instTyAtEll) (A iPoly v1))
  check Empty iPolySelf iPolyType

  -- 具体的なレベル l0, l2 へのインスタンス化と Lvl 型自身への適用
  let idOnLvl = A (A (A iPoly l0) Lvl) l2
  check Empty idOnLvl Lvl

  -- 累積性 (U 1 ≼ U 2) により iPoly l3 (U 2) (: U 2 -> U 2) に U 0 (: U 1 ≼ U 2) を直接渡す
  let cumulPolyApp = A (A (A iPoly l3) type2) type0
  check Empty cumulPolyApp type2
  check Empty cumulPolyApp type3

  Right (conv iPolySelf iPoly && conv idOnLvl l2 && conv cumulPolyApp type0)

-- 2. 独立した宇宙レベル変数 ℓ1, ℓ2 と具体的な U 0 が混在する依存 Vec への sPoly 適用テスト
vecPolyTest :: Either String ()
vecPolyTest = do
  let ctx1   = Extend Empty Lvl                                               -- ℓ1 : Lvl
      ctx2   = Extend ctx1 Lvl                                                -- ℓ2 : Lvl
      ctx3   = Extend ctx2 type0                                              -- Nat : U 0
      ctx4   = Extend ctx3 (arr v1 v1)                                        -- succ : Nat -> Nat
      ctx5   = Extend ctx4 (arr v2 (U v4))                                    -- Vec : Nat -> U ℓ1
      vconsT = Pi v3 (arr v4 (arr (A v2 v1) (A v2 (A v3 v1))))
      ctx6   = Extend ctx5 vconsT                                             -- vcons
      vecCtx = Extend ctx6 (Pi v4 (A v3 v1))                                  -- g : Π(n : Nat). Vec n
      -- vecCtx 内: g=v1, vcons=v2, Vec=v3, succ=v4, Nat=v5, ℓ2=v6, ℓ1=v7
      cVec   = L v5 (L (A v4 v1) (A v5 (A v6 v2)))                            -- Π(n:Nat). Vec n -> U ℓ1
      fVec   = L v5 (A (A v3 v1) v1)                                          -- λ(n:Nat). vcons n n
      -- sPoly を (ℓ1, ℓ1, ℓ1 ⊔ ℓ2) でインスタンス化:
      --   * Nat  : U 0 ≼ U ℓ1 （最小レベル 0 <= ℓ1 の多相累積性）
      --   * cVec : Π(n:Nat). Vec n -> U ℓ1 ≼ Π(n:Nat). Vec n -> U (ℓ1 ⊔ ℓ2) （上限半束の共変累積性）
      sInst      = A (A (A sPoly v7) v7) (LMax v7 v6)
      term       = A (A (A (A (A sInst v5) v3) cVec) fVec) v1
      expectedTy = Pi v5 (A v4 (A v5 v1))                                     -- Π(n : Nat). Vec (succ n)
  check vecCtx term expectedTy
  check vecCtx expectedTy (U v7)                                              -- 最小ソート U ℓ1
  check vecCtx expectedTy (U (LMax (next Univ v6) v7))                        -- 累積ソート U ((ℓ2 + 1) ⊔ ℓ1)

-- 3. 超限宇宙 Uω 上の高階宇宙多相（宇宙多相関数を引数にとる関数）テスト
omegaHigherRankTest :: Either String Bool
omegaHigherRankTest = do
  -- Uω 上の多相恒等関数 iOmega : Π(P : Uω). Π(p : P). P  (: Uω[△])
  let iOmegaType = Pi omega0 (Pi v1 v2)
      iOmega     = L  omega0 (L  v1 v1)
  check Empty iOmegaType omega1
  check Empty iOmega iOmegaType

  -- iOmega に宇宙多相関数 (iPoly : iPolyType : Uω) を渡して実体化
  let polyViaOmega = A (A iOmega iPolyType) iPoly
  check Empty polyViaOmega iPolyType

  -- ランク2宇宙多相: 「任意の多相恒等関数 p : ∀ℓ. Π(A:U ℓ). A -> A を受け取り、
  -- p l1 と p l0 を自己合成して単相恒等関数 Π(A:U 0). A -> A を返す」高階関数 (: Uω)
  let monoIdTy        = Pi type0 (Pi v1 v2)
      rank2ElimType   = arr iPolyType monoIdTy
      rank2Elim       = L iPolyType (A (A (A v1 l1) monoIdTy) (A v1 l0))
      appliedRank2    = A rank2Elim polyViaOmega
  check Empty rank2ElimType omega0
  check Empty rank2Elim rank2ElimType
  check Empty appliedRank2 monoIdTy

  Right (conv appliedRank2 (A iPoly l0))

-- 4. レベル半束の等式・不等式（交換律・結合律・冪等律・吸収律・+1分配律）テスト
semilatticeLawsTest :: Either String Bool
semilatticeLawsTest = do
  -- 文脈: ℓ1 : Lvl, ℓ2 : Lvl, P : Lvl -> U 0
  let ctx = Extend (Extend (Extend Empty Lvl) Lvl) (arr Lvl type0)
      -- ctx 内: P = v1, ℓ2 = v2, ℓ1 = v3
      lhs = next Univ (LMax v3 v2)                                            -- (ℓ1 ⊔ ℓ2)[△]
      rhs = LMax (LMax (next Univ v2) l1) (LMax v3 (next Univ v3))            -- ((ℓ2[△] ⊔ 1) ⊔ (ℓ1 ⊔ ℓ1[△]))
  -- P lhs と P rhs が型レベルで βυ+半束同値になることを確認
  let eqInTypeFam = conv (A v1 lhs) (A v1 rhs)
      eqInUniv    = conv (U lhs) (U rhs)
      -- 2 <= (ℓ1 + 2) ⊔ ℓ2 は恒真、3 <= (ℓ1 + 2) ⊔ ℓ2 は偽
      leq2Valid   = subType type2 (U (LMax (next Univ (next Univ v3)) v2))
      leq3Invalid = not (subType type3 (U (LMax (next Univ (next Univ v3)) v2)))
  check ctx (A v1 lhs) type0
  Right (eqInTypeFam && eqInUniv && leq2Valid && leq3Invalid)

-- 5. パラドックス防止・不正適用の拒否テスト
paradoxRejectionTest :: Bool
paradoxRejectionTest =
  let monoId0     = A iPoly l0
      monoId0Ty   = Pi type0 (Pi v1 v2)
      -- (a) 宇宙多相型 iPolyType はいかなる有限宇宙 U 3 にも属さない
      notFinite   = isLeft (check Empty iPolyType type3)
      -- (b) 超限宇宙 Uω をレベル引数 ℓ : Lvl に渡す自己参照は型エラー
      noOmegaLvl  = isLeft (infer Empty (A iPoly omega0))
      -- (c) ドメインが Uω[△] に属する Π(f : Uω -> Lvl). U (f iPolyType) は Uω ではなく Uω[△] に押し上げられる
      largeDomPi  = Pi (arr omega0 Lvl) (U (A v1 iPolyType))
      pushedUpOk  = check Empty largeDomPi omega1 == Right ()
      notImpredOm = isLeft (check Empty largeDomPi omega0)
      -- (d) 同レベル l0 での単相自己適用は拒否される
      noSameSelf  = isLeft (infer Empty (A (A monoId0 monoId0Ty) monoId0))
      -- (e) レベルでも宇宙でもない通常の型 (U 0 -> U 0) への Shift Univ (△) は拒否される
      noArrUShift = isLeft (infer Empty (next Univ (arr star star)))
  in notFinite && noOmegaLvl && pushedUpOk && notImpredOm && noSameSelf && noArrUShift

main :: IO ()
main = do
  print ("--- Universe-Polymorphic Combinators (in Uω) ---", ())
  print ("iPolyType : Uω", check Empty iPolyType omega0)
  print ("kPolyType : Uω", check Empty kPolyType omega0)
  print ("sPolyType : Uω", check Empty sPolyType omega0)
  print ("iPoly : iPolyType", check Empty iPoly iPolyType)
  print ("kPoly : kPolyType", check Empty kPoly kPolyType)
  print ("sPoly : sPolyType", check Empty sPoly sPolyType)
  print ("skiPoly : iPolyType", check Empty skiPoly iPolyType)
  print ("skiPoly == iPoly", conv skiPoly iPoly)

  print ("--- Polymorphic Instantiation, Cumulativity & Higher-Rank Tests ---", ())
  print ("Universe hierarchy (U 0 : U 3 and U 3 : Uω)", (check Empty type0 type3, check Empty type3 omega0))
  print ("Polymorphic self-application across ℓ and ℓ[△]", polySelfAppTest)
  print ("Multi-level dependent Vec with sPoly", vecPolyTest)
  print ("Higher-rank Uω polymorphism", omegaHigherRankTest)
  print ("Level join-semilattice laws", semilatticeLawsTest)
  print ("Paradox & ill-typed shift rejections", paradoxRejectionTest)

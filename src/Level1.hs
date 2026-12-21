-- | Вывод типов для замкнутых термов по Карри.
module Level1 where

import Control.Monad (when)
import Control.Monad.Except (MonadError, throwError)
import Data.Bifunctor (bimap)
import Data.Map qualified as Map
import Data.Set qualified as Set
import Syntax
import Types
import MetaUtils (todo)


-- 1.1. Построение ограничений.
--
-- Допишите ветви Lam, App и If в equations. Последний аргумент —
-- ожидаемый тип терма.

equations :: Env -> Expr -> Ty -> Infer [Equation]
equations env@(Env types) term expected = case term of
  Const _ -> pure [(expected, TInt)]
  BinOp op l r -> do
    left <- equations env l TInt
    right <- equations env r TInt
    let result = if op == Eq then TBool else TInt
    pure ((expected, result) : left ++ right)
  Var name -> case Map.lookup name types of
    Nothing -> throwError ("Свободная переменная: " <> name)
    Just ty -> pure [(expected, ty)]
  Lam name expr -> do
    arg <- fresh
    res <- fresh
    let newEnv = Env $ Map.insert name arg types
    exprRes <- equations newEnv expr res
    pure ((expected, arg :-> res) : exprRes)
  App l r -> do
    newVar <- fresh
    left <- equations env l (newVar :-> expected)
    right <- equations env r newVar
    pure (left ++ right)
  If c t e -> do
    cond <- equations env c TBool
    th <- equations env t expected
    el <- equations env e expected
    pure (cond ++ th ++ el)


-- 1.2. Главный унификатор.
--
-- Найдите наиболее общий унификатор двух типов. Если его нет,
-- сообщите причину отказа.

unify :: MonadError String m => Ty -> Ty -> m SubstTy
unify l r = case (l, r) of
  (TInt, TInt) -> pure $ substTyOf []
  (TBool, TBool) -> pure $ substTyOf []
  
  (arg :-> res, arg_r :-> res_r) -> do
    right <- unify res res_r
    let right_arg = appSubstTy right arg
    let right_arg_r = appSubstTy right arg_r
    left <- unify right_arg right_arg_r
    pure (left <> right)
  (arrow@(_ :-> _), other) -> unify other arrow

  (TVar name, arrow@(_ :-> _)) -> do
    when (Set.member name (freeTVars arrow)) $ throwError "Бесконечный тип"
    pure $ substTyOf [(name, r)]
  (TVar name, other) -> pure $ substTyOf [(name, other)] 
  (other, TVar name) -> pure $ substTyOf [(name, other)] 

  _ -> throwError "Типы не соответствуют"


-- 1.3. Решение системы уравнений.
--
-- Решите систему, выбирая по одному уравнению и накапливая подстановку.
-- В системе [a ~ b → b, b ~ Int] итоговая подстановка переводит a в Int → Int.
-- В Types даны применение и композиция подстановок.

solve :: MonadError String m => [Equation] -> m SubstTy
solve [] = pure mempty
solve ((l, r):xs) = do
  next <- solve xs
  let l1 = appSubstTy next l
  let r1 = appSubstTy next r
  curr <- unify l1 r1
  pure (curr <> next)


-- 1.4. Главный тип замкнутого терма.
--
-- Найдите главный тип замкнутого терма, применив решение системы ограничений
-- к типу корня. Если у терма нет типа, верните ошибку.

inferClosed :: Expr -> Either String Ty
inferClosed _term = runInfer do
  main_type <- fresh
  eqs <- equations (envOf []) _term main_type
  substs <- solve eqs
  pure (appSubstTy substs main_type)

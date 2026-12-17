/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:45:25 +08:00
-/
import CatLib.FusionCategory.Symmetric.GlobalSplitting

noncomputable section
open CategoryTheory MonoidalCategory Limits CatLib CatLib.Tannaka
open TensorPermutation

universe v w u
variable (k : Type w) [Field k] [CharZero k] {A : Type u} [SmallCategory A]
    [Abelian A] [Linear k A] [MonoidalCategory A] [RigidCategory A]
    [MonoidalPreadditive A] [IsTensorCategory k A] [SymmetricCategory A]

example (h : ∀ X : A, ∃ (n : ℕ) (W : Type v) (_ : AddCommGroup W) (_ : Module k W)
      (_ : Nontrivial W) (π : Representation k (Equiv.Perm (Fin n)) W),
      ∀ Y : A, ∀ t : schurPoints k π X Y, t = 0) :
    ∃ (K : Type u) (_ : Field K) (_ : Algebra k K) (G : A ⥤ ModuleCat.{u} K)
      (_ : G.Monoidal) (z : TensorAut G), IsSuperFiberFunctorOver k G z :=
  exists_superFiberFunctorOver_of_zero_schurPoints k h

example [IsAlgClosed k] (h : HasSubexponentialGrowth A) :
    ∃ (K : Type u) (_ : Field K) (_ : Algebra k K) (G : A ⥤ ModuleCat.{u} K)
      (_ : G.Monoidal) (z : TensorAut G), IsSuperFiberFunctorOver k G z :=
  h.exists_superFiberFunctorOver k

#print axioms ReducedProduct.DepGerm.mk_eq
#print axioms ReducedProduct.category
#print axioms ReducedProduct.linear
#print axioms ReducedProduct.monoidal
#print axioms ReducedProduct.symmetric
#print axioms ReducedProduct.monoidalLinear
#print axioms ReducedProduct.nonzero
#print axioms ReducedProduct.functor
#print axioms ReducedProduct.braidedFunctor
#print axioms ReducedProduct.linearFunctor
#print axioms ReducedProduct.splitting
#print axioms ReducedProduct.oddLine
#print axioms ReducedProduct.frame_of_profile
#print axioms ReducedProduct.frame
#print axioms SplittingTarget.stage
#print axioms SplittingTarget.specialize
#print axioms exists_superFiberFunctorOver_of_relations
#print axioms exists_superFiberFunctorOver_of_zero_schurPoints
#print axioms HasSubexponentialGrowth.exists_superFiberFunctorOver

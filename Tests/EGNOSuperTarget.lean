/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:01:06 +08:00
-/
import CatLib.FusionCategory.Symmetric.SuperTarget

noncomputable section
open CategoryTheory MonoidalCategory Limits CatLib CatLib.SplittingTarget
attribute [local instance] Abelian.hasFiniteBiproducts
universe v u w
variable {k : Type w} [Field k] [CharZero k] {C : SplittingTarget.{v,u} k}
    {A : Type*} [Category* A] [Abelian A] [Linear k A] [MonoidalCategory A]
    [RigidCategory A] [MonoidalPreadditive A] [IsTensorCategory k A]
    [SymmetricCategory A] (J : A ⥤ C.obj) [J.Additive] [J.Braided] [J.Linear k]
    [PreservesFiniteColimits J]

example [IsAlgClosed k] (growth : HasSubexponentialGrowth A)
    {ι τ : Type*} [Finite ι] [Finite τ]
    (S : ι → ShortComplex A) (hs : ∀ i, (S i).ShortExact) (X : τ → A) :
    ∃ (D : SplittingTarget.{v,u} k) (e : Extension C D) (L : D.obj),
      Nonempty (OddLine L) ∧ IsTensorFunctor k (J ⋙ e.F) ∧
      (∀ i, Nonempty ((S i).map (J ⋙ e.F)).Splitting) ∧
      ∀ i, ∃ (m : ℕ) (p : Fin m → Bool),
        Nonempty (e.F.obj (J.obj (X i)) ≅ ⨁ fun j => if p j then L else 𝟙_ D.obj) :=
  split_families_of_growth (C := C) J S hs X growth

#print axioms Involutions.hasSeparator
#print axioms Involutions.average
#print axioms Involutions.compact_const
#print axioms Involutions.parity
#print axioms Involutions.oddSquare
#print axioms Involutions.dual
#print axioms Involutions.oddLine
#print axioms Involutions.braided_const
#print axioms withParity
#print axioms trivialInvolution
#print axioms split_families
#print axioms split_families_of_growth

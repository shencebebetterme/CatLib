/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 00:08:01 +08:00
-/
import CatLib.FusionCategory.Witt.Uniqueness

/-! # Clients for internal End separability and anisotropic uniqueness

The comparison in the last example gives a braided tensor equivalence
of the two factors from an actual decomposition of the center.
-/

noncomputable section
open CatLib CategoryTheory MonoidalCategory
universe u v w

section
variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type u} [Category.{v} C] [FusionCategory k C]
  {M : Type w} [Category.{v} M] [Abelian M] [MonoidalLeftAction C M]

example {m : M} {H : M → C} (h : ∀ n, ModuleInternalHom C m n (H n))
    (ss : ∀ n : M, IsFiniteSemisimple n) :
    IsSeparableAlgebraObject (ModuleInternalHom.endAlgebra (h m)).X :=
  ModuleInternalHom.separable_endAlgebra k h ss

variable [BraidedCategory C] {B : Type w} [Category.{v} B] [FusionCategory k B]
  (J : C ⥤ Center B) [J.Braided] [J.Additive] [J.Linear k]

example {R : B ⥤ C} (a : J ⋙ Center.forget B ⊣ R) :
    IsConnectedEtaleAlgebraObject k (TensorFunctor.inducedUnitAlgebra a).X :=
  TensorFunctor.inducedUnit_connectedEtale k J a

example (h : IsCompletelyAnisotropic k C) :
    (J ⋙ Center.forget B).FullyFaithful :=
  TensorFunctor.fullyFaithfulOfAnisotropic k J h
end

section
open Witt
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X Y : Model k} {B : Type (u+1)} [Category.{u} B] [FusionCategory k B]

example (p : Product X Y.reverse (Witt.center k B))
    (hx : IsCompletelyAnisotropic k X.C) (hy : IsCompletelyAnisotropic k Y.C) :
    LinearBraidedEquivalence k X.C Y.C :=
  p.anisotropicEquivalence hx hy

example (X : Model k) (h : IsCompletelyAnisotropic k X.C) :
    LinearBraidedEquivalence k X.C X.C :=
  X.centerProduct.anisotropicEquivalence h h
end

#print axioms CatLib.projective_of_adjunction_monad
#print axioms CatLib.ModuleInternalHom.separable_endAlgebra
#print axioms CatLib.TensorFunctor.inducedUnit_connectedEtale
#print axioms CatLib.TensorFunctor.fullyFaithfulOfAnisotropic
#print axioms CatLib.FusionCenter.equivalenceOfCentralizingLifts
#print axioms CatLib.Witt.Product.anisotropicFactorEquivalences
#print axioms CatLib.Witt.Product.anisotropicEquivalence

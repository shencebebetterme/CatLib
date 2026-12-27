/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 00:25:21 +08:00
-/
import CatLib.FusionCategory.Witt.Cancellation
import CatLib.FusionCategory.Witt.DeligneProduct

/-! # Categorical clients for equality and zero in the Witt group -/

noncomputable section
open CatLib CatLib.Witt CategoryTheory
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X Y Z : Model k}

-- The product relation holds for every braided Deligne realization.
example (T : X.C × Y.C ⥤ Z.C) [T.Monoidal] (h : TensorCategory.IsDeligneProduct k T)
    (hb : TensorCategory.IsProdBraided T) : classOf X + classOf Y = classOf Z :=
  (Product.ofDeligne (X := X) (Y := Y) (Z := Z) T h hb).add

example (p : Product X Y Z) : LinearBraidedEquivalence k (X.tensor Y).C Z.C :=
  p.equivalence

-- Start with equality in the quotient, with no chosen stabilization or center.
example (h : classOf X = classOf Y) : ∃ (B : Type (u+1)) (_ : Category.{u} B)
    (_ : FusionCategory k B), Nonempty (LinearBraidedEquivalence k
      (X.tensor Y.reverse).C (Center B)) :=
  (class_eq_iff_isCenter X Y).mp h

example (h : StablyEquivalent X Y) (hx : IsCompletelyAnisotropic k X.C)
    (hy : IsCompletelyAnisotropic k Y.C) :
    Nonempty (LinearBraidedEquivalence k X.C Y.C) :=
  anisotropic_unique ((class_eq_iff_stablyEquivalent X Y).mpr h) hx hy

example (h : classOf X = 0) : ∃ A : Mon X.C, IsLagrangianAlgebra k A.X :=
  (class_eq_zero_iff_hasLagrangian X).mp h

-- Condensing a fixed category along two different algebras gives equivalent
-- local categories as soon as both are completely anisotropic.
example (A B : X.C) [MonObj A] [MonObj B] (a : IsConnectedEtaleAlgebraObject k A)
    (b : IsConnectedEtaleAlgebraObject k B) :
    letI := LocalModules.braidedFusion k A a
    letI := LocalModules.braidedFusion k B b
    IsCompletelyAnisotropic k (LocalModules A) →
    IsCompletelyAnisotropic k (LocalModules B) →
    Nonempty (LinearBraidedEquivalence k (LocalModules A) (LocalModules B)) := by
  intro ha hb
  exact anisotropic_unique ((condensation X A a).symm.trans (condensation X B b)) ha hb

#print axioms DeligneTensorProduct.braidedLift
#print axioms FusionImage.braidedEquivalence
#print axioms Witt.Product.ofDeligne
#print axioms Witt.tensorAssoc
#print axioms Witt.class_eq_iff_lagrangian_product
#print axioms Witt.class_eq_iff_isCenter
#print axioms Witt.class_eq_iff_stablyEquivalent
#print axioms Witt.class_eq_zero_iff_hasLagrangian
#print axioms Witt.class_eq_zero_iff_isCenter
#print axioms Witt.exists_unique_anisotropic

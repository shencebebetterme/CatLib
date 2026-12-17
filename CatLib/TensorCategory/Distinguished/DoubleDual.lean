/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:15:33 +08:00
-/
module

public import CatLib.TensorCategory.Distinguished.Tensor
public import CatLib.TensorCategory.OneSidedRigidity

/-! # Double-dual formulas for projective covers and simples (EGNO 6.4.3)

The isomorphisms here are objectwise. A monoidal natural isomorphism, as in
Radford's theorem, requires separate coherence arguments.
-/

@[expose] public section
namespace CatLib
open CategoryTheory MonoidalCategory

set_option backward.isDefEq.respectTransparency false
attribute [local instance 2000] RightRigidCategory.rightDual LeftRigidCategory.leftDual

section Covers

variable (k : Type*) [Field k] {C : Type*} [Category* C] [FiniteTensorCategory k C]
    {P X : C} {p : P ⟶ X}
include k

/-- The double dual of a cover is a cover of the double dual. -/
theorem IsProjectiveCover.doubleDual_map (hp : IsProjectiveCover p) :
    IsProjectiveCover ((doubleDual C).map p) := by
  have := RingCategory.doubleDual_isEquivalence k C
  exact hp.map_of_equivalence (doubleDual C)

/-- In particular, any cover chosen for the double dual has the expected source. -/
theorem IsProjectiveCover.doubleDual_cover_iso {Q : C} {q : Q ⟶ ((Xᘁ : C)ᘁ : C)}
    (hp : IsProjectiveCover p) (hq : IsProjectiveCover q) :
    Nonempty (((Pᘁ : C)ᘁ : C) ≅ Q) :=
  (hp.doubleDual_map k).nonempty_iso k hq

end Covers

namespace IsDistinguishedObject

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FiniteTensorCategory k C] {D : C} (hD : IsDistinguishedObject D)
include hD

/-- Dualize the first projective formula, reverse the tensor factors, and apply
the same formula to a projective cover of the opposite dual. -/
theorem doubleDual_projective_iso {P X R : C} [Simple X] {p : P ⟶ X}
    {r : R ⟶ (ᘁ(ᘁX : C) : C)} (hp : IsProjectiveCover p) (hr : IsProjectiveCover r) :
    Nonempty (((Pᘁ : C)ᘁ : C) ≅ ((Dᘁ : C) ⊗ R) ⊗ D) := by
  have := simple_leftDual_of_simple k X
  obtain ⟨Q, q, hq⟩ := FiniteAbelianCategory.exists_cover (k := k) (ᘁX : C)
  obtain ⟨e⟩ := hD.dual_projective_iso k hp hq
  obtain ⟨f⟩ := hD.dual_projective_iso k hq hr
  exact ⟨(dualIso e).symm ≪≫ rightDualTensorIso Q D ≪≫
    whiskerLeftIso (Dᘁ : C) f ≪≫ (α_ _ _ _).symm⟩

/-- EGNO 6.4.3 in the notation of a chosen cover on each side of the formula. -/
theorem doubleDual_covers_iso {X Q R : C} [Simple X] {q : Q ⟶ ((Xᘁ : C)ᘁ : C)}
    {r : R ⟶ (ᘁ(ᘁX : C) : C)} (hq : IsProjectiveCover q) (hr : IsProjectiveCover r) :
    Nonempty (Q ≅ ((Dᘁ : C) ⊗ R) ⊗ D) := by
  obtain ⟨_, _, hp⟩ := FiniteAbelianCategory.exists_cover (k := k) X
  obtain ⟨e⟩ := hp.doubleDual_cover_iso k hq
  obtain ⟨f⟩ := hD.doubleDual_projective_iso k hp hr
  exact ⟨e.symm ≪≫ f⟩

/-- EGNO 6.4.3 for simple objects, by passing to the simple tops of the covers. -/
theorem doubleDual_simple_iso (X : C) [Simple X] :
    Nonempty (((Xᘁ : C)ᘁ : C) ≅ ((Dᘁ : C) ⊗ (ᘁ(ᘁX : C) : C)) ⊗ D) := by
  have := simple_leftDual_of_simple k X
  have := simple_leftDual_of_simple k (ᘁX : C)
  obtain ⟨_, _, hp⟩ := FiniteAbelianCategory.exists_cover (k := k) X
  obtain ⟨_, _, hr⟩ := FiniteAbelianCategory.exists_cover (k := k) (ᘁ(ᘁX : C) : C)
  obtain ⟨e⟩ := hD.doubleDual_projective_iso k hp hr
  have := RingCategory.doubleDual_isEquivalence k C
  have := simple_obj (doubleDual C) X
  have := ((hD.isTensorInvertible k).dual (Dᘁ : C)).isEquivalence_tensorLeft
  have := (hD.isTensorInvertible k).isEquivalence_tensorRight
  let T := tensorLeft (Dᘁ : C) ⋙ tensorRight D
  have : Simple (((Dᘁ : C) ⊗ (ᘁ(ᘁX : C) : C)) ⊗ D) := simple_obj T (ᘁ(ᘁX : C) : C)
  exact (hp.doubleDual_map k).simple_iso k (hr.map_of_equivalence T) e

end IsDistinguishedObject
end CatLib

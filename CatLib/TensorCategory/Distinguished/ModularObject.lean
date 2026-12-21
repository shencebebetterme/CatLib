/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 16:36:06 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.NakayamaInverse
public import CatLib.TensorCategory.Distinguished.RadfordTensor
public import CatLib.TensorCategory.Distinguished.UnimodularEquivalence

/-! # The modular object over an arbitrary field

The projective pairing represents the coend of Proposition 3.13.
Applying the same construction in the opposite category gives a preimage
of the unit, hence inverse objects on both sides by rigidity.
-/

@[expose] public section
noncomputable section
namespace CatLib.Radford
open CategoryTheory MonoidalCategory Category Limits
set_option backward.isDefEq.respectTransparency false
attribute [local instance 2000] LeftRigidCategory.leftDual RightRigidCategory.rightDual
variable {k : Type*} [Field k] {C : Type*} [Category* C] [FiniteMultitensorCategory k C]


variable (k C) in
def modular : C := (ProjectiveNakayama.exists_pair k (𝟙_ C)).choose

variable (k C) in
def modularPair : Pairing k (modular k C) :=
  let d := (ProjectiveNakayama.exists_pair k (𝟙_ C)).choose_spec.some
  ⟨d.form,d.natural⟩

namespace Pairing
variable {D E : C} (t : Pairing k D)

def nakayama : ProjectiveNakayama.Pair k (𝟙_ C) D := ⟨t.form,t.natural⟩

include t in
theorem unique (e : Pairing k E) : Nonempty (D ≅ E) := by
  obtain ⟨i,_⟩ := exists_iso_of_projective_yoneda
    (fun P _ => ((t.form P).trans (e.form P).symm).toEquiv) (by
      intro P Q _ _ f g
      apply (e.form P).injective
      ext a
      change e.form P ((e.form P).symm _) _ = e.form P (f ≫ (e.form Q).symm _) _
      rw [e.natural,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
      exact t.natural f g a)
  exact ⟨i⟩

include t in
theorem invertible : IsTensorInvertible D := by
  obtain ⟨X,⟨h⟩⟩ := ProjectiveNakayama.exists_preimage k
    (fun P _ => injective_of_projective P) (𝟙_ C)
  let L := (ᘁX : C)
  let R := (Xᘁ : C)
  let U := (ᘁL : C)
  let V := (Rᘁ : C)
  obtain ⟨e,_⟩ := exists_iso_of_projective_yoneda
    (X := U ⊗ D) (Y := 𝟙_ C)
    (fun P _ => ((t.leftForm X L U P).trans (h.form P).symm).toEquiv) (by
      intro P Q _ _ f g
      apply (h.form P).injective
      ext a
      change h.form P ((h.form P).symm _) _ = h.form P (f ≫ (h.form Q).symm _) _
      rw [h.natural,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
      exact t.leftForm_natural X L U P f g a)
  let d : D ⊗ V ≅ 𝟙_ C := (t.component X).symm ≪≫ e
  let i : U ≅ V := (ρ_ U).symm ≪≫ whiskerLeftIso _ d.symm ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso e _ ≪≫ λ_ V
  exact ⟨V,⟨d⟩,⟨whiskerRightIso i.symm _ ≪≫ e⟩⟩

end Pairing

variable (k C) in
theorem modular_invertible : IsTensorInvertible (modular k C) := (modularPair k C).invertible

theorem modular_distinguished [IsAlgClosed k] {M : Type*} [Category* M] [FiniteTensorCategory k M]
    {D : M} (h : IsDistinguishedObject D) : Nonempty (modular k M ≅ D) :=
  (modularPair k M).unique (pairing k h)

end CatLib.Radford

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:11 +08:00
-/
module

public import CatLib.TensorCategory.Pivotal.Trace

public import CatLib.TensorCategory.Pivotal.SimpleLifts
public import Mathlib.LinearAlgebra.Trace
public import CatLib.TensorCategory.Pivotal.PivotalGlobalDimension

/-! # The second Frobenius–Schur sign

The pivotal transpose acts by one sign on forms on a self-dual simple.
This file treats the indicator on the base category; identifying it with
the trace of the squared twist on central induction is a further step.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CatLib.FusionCenter CategoryTheory CategoryTheory.MonoidalCategory
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory ℂ C]

/-- Transpose a bilinear form using the given pivot. -/
def pivotalTranspose (p : PivotalStructure C) (X : C) : Module.End ℂ (X ⟶ (Xᘁ : C)) where
  toFun f := p.iso.hom.app X ≫ fᘁ
  map_add' f g := by simp [rightAdjointMate]
  map_smul' r f := by simp [rightAdjointMate]

/-- The transpose of every form on a self-dual simple is its common
Frobenius–Schur sign times the form. -/
theorem selfDualSimple_indicator_sign (p : PivotalStructure C) (X : C) [Simple X] (e : X ≅ Xᘁ) :
    ∃ c : ℂ, (c = 1 ∨ c = -1) ∧ ∀ f : X ⟶ (Xᘁ : C), pivotalTranspose p X f = c • f := by
  let s := selfDualLift e
  obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id ℂ (show X ⟶ X from p.iso.hom.app X ≫ s.inv)
  have hs : p.iso.hom.app X = c • s.hom := by simpa [Linear.smul_comp] using (hc =≫ s.hom).symm
  let v := selfDualCup e
  let w := v ≫ (s.hom ⊗ₘ s.hom) ≫ (doubleDualTensor X X).hom
  have nz : w ≠ 0 := by
    intro h
    have : v ≫ ((s ⊗ᵢ s) ≪≫ doubleDualTensor X X).hom = 0 := h
    exact selfDualCup_ne_zero ℂ e ((cancel_mono ((s ⊗ᵢ s) ≪≫ doubleDualTensor X X).hom).mp (by simpa using this))
  have he : v ≫ p.iso.hom.app (X ⊗ X) = (doubleDualUnit (C := C)).hom ≫ (doubleDual C).map v :=
    (p.iso.hom.naturality v).trans (by rw [pivotal_unit_component])
  rw [p.tensor, hs, ← selfDualCup_intertwines e] at he
  have scale : (c*c) • w = (1 : ℂ) • w := by
    simpa [w, s, v, tensorHom_def, Linear.smul_comp, Linear.comp_smul, smul_smul] using he
  have hc2 : c * c = 1 := (smul_left_injective ℂ nz) scale
  refine ⟨c, mul_self_eq_one_iff.mp hc2, ?_⟩
  intro f
  obtain ⟨a, ha⟩ := endomorphism_simple_eq_smul_id ℂ (f ≫ e.inv)
  have hf : f = a • e.hom := by simpa [Linear.smul_comp] using (ha =≫ e.hom).symm
  have ht : pivotalTranspose p X e.hom = c • e.hom := by
    change p.iso.hom.app X ≫ e.homᘁ = _
    rw [hs, Linear.smul_comp]
    apply congrArg (c • ·)
    change (e.hom ≫ (dualIso e).inv) ≫ (dualIso e).hom = e.hom
    simp
  rw [hf, map_smul, ht, smul_comm]

/-- The second indicator is the trace of the pivotal transpose on the space of forms. -/
def secondIndicator (p : PivotalStructure C) (X : C) : ℂ :=
  LinearMap.trace ℂ _ (pivotalTranspose p X)

/-- A self-dual simple has second Frobenius–Schur indicator +1 or −1. -/
theorem secondIndicator_selfDual (p : PivotalStructure C) (X : C) [Simple X] (e : X ≅ Xᘁ) :
    secondIndicator p X = 1 ∨ secondIndicator p X = -1 := by
  obtain ⟨c, hc, ht⟩ := selfDualSimple_indicator_sign p X e
  have dim : Module.finrank ℂ (X ⟶ (Xᘁ : C)) = 1 :=
    (Linear.homCongr ℂ (Iso.refl X) e.symm).finrank_eq.trans (finrank_endomorphism_simple_eq_one ℂ X)
  have h : pivotalTranspose p X = c • LinearMap.id := LinearMap.ext ht
  have v : secondIndicator p X = c := by simp [secondIndicator, h, LinearMap.trace_id, dim]
  rwa [v]


/-- Isomorphic objects have the same second Frobenius–Schur indicator. -/
theorem secondIndicator_iso (p : PivotalStructure C) {X Y : C} (e : X ≅ Y) :
    secondIndicator p X = secondIndicator p Y := by
  let E := Linear.homCongr ℂ e (dualIso e).symm
  have intertwine (f : X ⟶ (Xᘁ : C)) :
      pivotalTranspose p Y (E f) = E (pivotalTranspose p X f) := by
    change p.iso.hom.app Y ≫ ((e.inv ≫ f) ≫ e.invᘁ)ᘁ =
      (e.inv ≫ (p.iso.hom.app X ≫ fᘁ)) ≫ e.invᘁ
    simp only [comp_rightAdjointMate, Category.assoc]
    have natural := (p.iso.hom.naturality e.inv).symm
    change p.iso.hom.app Y ≫ (e.invᘁ)ᘁ = e.inv ≫ p.iso.hom.app X at natural
    rw [← Category.assoc (p.iso.hom.app Y), natural, Category.assoc]
  have h : E.conj (pivotalTranspose p X) = pivotalTranspose p Y := by
    ext f
    obtain ⟨g, rfl⟩ := E.surjective f
    simpa using (intertwine g).symm
  exact (LinearMap.trace_conj' (pivotalTranspose p X) E).symm.trans (congrArg _ h)

/-- A simple object with a distinct dual has second indicator zero. -/
theorem secondIndicator_of_not_selfDual (p : PivotalStructure C) (X : C) [Simple X]
    (h : ¬ Nonempty (X ≅ Xᘁ)) : secondIndicator p X = 0 := by
  let : Simple (Xᘁ : C) := simple_rightDual ℂ X
  let : Subsingleton (X ⟶ (Xᘁ : C)) :=
    Module.finrank_zero_iff.mp (finrank_hom_simple_simple_eq_zero_of_not_iso ℂ (fun e => h ⟨e⟩))
  have hz : pivotalTranspose p X = 0 := LinearMap.ext fun _ => Subsingleton.elim _ _
  simp [secondIndicator, hz]

attribute [local instance 2000] RightRigidCategory.rightDual

/-- The tensor unit has second indicator one. -/
theorem secondIndicator_unit (p : PivotalStructure C) : secondIndicator p (𝟙_ C) = 1 := by
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit ℂ
  let e := (unitRightDual (C := C)).symm
  have he : pivotalTranspose p (𝟙_ C) e.hom = e.hom := by
    change p.iso.hom.app (𝟙_ C) ≫ (unitRightDual (C := C)).invᘁ = (unitRightDual (C := C)).inv
    rw [pivotal_unit_component]
    change ((unitRightDual (C := C)).inv ≫ (dualIso unitRightDual).hom) ≫ (dualIso unitRightDual).inv = _
    simp
  obtain ⟨c, _, ht⟩ := selfDualSimple_indicator_sign p (𝟙_ C) e
  have nz : e.hom ≠ 0 := by
    intro zero
    exact id_nonzero (𝟙_ C) (by simpa [zero] using e.hom_inv_id.symm)
  have hc : c = 1 := smul_left_injective ℂ nz ((ht e.hom).symm.trans (he.trans (one_smul ℂ e.hom).symm))
  have dim : Module.finrank ℂ ((𝟙_ C) ⟶ (𝟙_ C)ᘁ) = 1 :=
    (Linear.homCongr ℂ (Iso.refl _) e.symm).finrank_eq.trans (finrank_endomorphism_simple_eq_one ℂ _)
  have id : pivotalTranspose p (𝟙_ C) = LinearMap.id := LinearMap.ext fun f => by
    rw [ht, hc, one_smul, LinearMap.id_apply]
  simp [secondIndicator, id, LinearMap.trace_id, dim]

/-- These are the three possible second indicators of a simple object. -/
theorem secondIndicator_simple (p : PivotalStructure C) (X : C) [Simple X] :
    secondIndicator p X = 0 ∨ secondIndicator p X = 1 ∨ secondIndicator p X = -1 := by
  by_cases h : Nonempty (X ≅ Xᘁ)
  · exact Or.inr (secondIndicator_selfDual p X h.some)
  · exact Or.inl (secondIndicator_of_not_selfDual p X h)

end CatLib

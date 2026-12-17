/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 05:54:44 +08:00
-/
module

public import CatLib.FusionCategory.Center.UnitHalfBraiding
public import CatLib.CategoryTheory.Linear.SchurIso
public import CatLib.TensorCategory.Classification

/-! # Products and orders of central lifts of the unit -/

@[expose] public section
noncomputable section
namespace CatLib.TensorIdentityAut
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- The central lifts of two tensor automorphisms multiply in the center
even if the original category has no braiding. -/
def centralUnitMulIso (s t : TensorIdentityAut C) :
    s.centralUnit ⊗ t.centralUnit ≅ (s*t).centralUnit := by
  refine Center.isoMk ⟨(λ_ (𝟙_ C)).hom, fun X => ?_⟩
  simp only [Center.tensor_β, Center.tensor_fst, Iso.trans_hom, whiskerLeftIso_hom,
    Iso.symm_hom, whiskerRightIso_hom]
  change (λ_ (𝟙_ C)).hom ▷ X ≫ (𝟙_ C) ◁ (s*t).app X ≫ (λ_ X).hom ≫ (ρ_ X).inv = _
  rw [mul_comm s t, mul_app]
  simp only [Category.assoc]
  change _ = (α_ (𝟙_ C) (𝟙_ C) X).hom ≫ (𝟙_ C) ◁ ((𝟙_ C) ◁ t.app X ≫ (λ_ X).hom ≫ (ρ_ X).inv) ≫
    (α_ (𝟙_ C) X (𝟙_ C)).inv ≫ ((𝟙_ C) ◁ s.app X ≫ (λ_ X).hom ≫ (ρ_ X).inv) ▷ (𝟙_ C) ≫
    (α_ X (𝟙_ C) (𝟙_ C)).hom ≫ X ◁ (λ_ (𝟙_ C)).hom
  monoidal

/-- Tensor powers of the lift agree with powers of the corresponding
automorphism of the identity. -/
def centralUnitPowIso (t : TensorIdentityAut C) (n : ℕ) :
    tensorPowerObject t.centralUnit n ≅ (t ^ n).centralUnit := by
  induction n with
  | zero => simpa [tensorPowerObject] using (centralUnitOneIso (C := C)).symm
  | succ n ih =>
    simpa only [tensorPowerObject, pow_succ'] using
      (whiskerLeftIso t.centralUnit ih ≪≫ centralUnitMulIso t (t ^ n))

/-- In a split fusion category an isomorphism between central unit lifts
has scalar underlying map. Cancelling it identifies the tensor automorphisms.
The source category does not need a braiding. -/
theorem eq_of_centralUnit_iso {k C : Type*} [Field k] [IsAlgClosed k] [Category* C]
    [FusionCategory k C] (s t : TensorIdentityAut C) (e : s.centralUnit ≅ t.centralUnit) : s = t := by
  let := FusionCategory.simpleUnit (C := C) k
  let u := (Center.forget C).mapIso e
  obtain ⟨c, eq⟩ := exists_unit_smul_id (split_of_isAlgClosed C k (𝟙_ C)) u
  change e.hom.f = (c : k) • 𝟙 (𝟙_ C) at eq
  apply TensorIdentityAut.ext
  intro X
  let cross (r : TensorIdentityAut C) := ((𝟙_ C) ◁ r.app X) ≫ (λ_ X).hom ≫ (ρ_ X).inv
  let v : 𝟙_ C ⟶ 𝟙_ C := e.hom.f
  have hv : v = (c : k) • 𝟙 (𝟙_ C) := eq
  have h : v ▷ X ≫ cross t = cross s ≫ X ◁ v := e.hom.comm X
  rw [hv] at h
  simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
    id_whiskerRight, whiskerLeft_id, Linear.smul_comp, Linear.comp_smul,
    Category.id_comp, Category.comp_id] at h
  have equal := (smul_right_injective _ c.ne_zero h).symm
  change (𝟙_ C) ◁ s.app X ≫ (λ_ X).hom ≫ (ρ_ X).inv =
    (𝟙_ C) ◁ t.app X ≫ (λ_ X).hom ≫ (ρ_ X).inv at equal
  let := (isTensorInvertible_unit (C := C)).isEquivalence_tensorLeft
  exact (tensorLeft (𝟙_ C)).map_injective ((cancel_mono ((λ_ X).hom ≫ (ρ_ X).inv)).mp equal)

end CatLib.TensorIdentityAut

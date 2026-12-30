/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 05:54:44 +08:00
-/
module

public import CatLib.FusionCategory.Center.UnitHalfBraiding
public import CatLib.TensorCategory.UnitScalar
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

section Scalars

variable {k : Type*} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [scalar : HasScalarEnd k (𝟙_ C)]
include k

/-- A nonzero intertwiner of central lifts of the unit forces equality
of the corresponding tensor automorphisms. -/
theorem eq_of_centralUnit_hom {s t : TensorIdentityAut C}
    (f : s.centralUnit ⟶ t.centralUnit) (hf : f.f ≠ 0) : s = t := by
  let v : 𝟙_ C ⟶ 𝟙_ C := f.f
  have nz := mt (scalar.coeff_eq_zero_iff v).mp hf
  apply TensorIdentityAut.ext
  intro X
  let cross (r : TensorIdentityAut C) := ((𝟙_ C) ◁ r.app X) ≫ (λ_ X).hom ≫ (ρ_ X).inv
  have h : v ▷ X ≫ cross t = cross s ≫ X ◁ v := f.comm X
  rw [scalar.eq_smul v] at h
  simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
    id_whiskerRight, whiskerLeft_id, Linear.smul_comp, Linear.comp_smul,
    Category.id_comp, Category.comp_id] at h
  have equal := (smul_right_injective _ nz h).symm
  change (𝟙_ C) ◁ s.app X ≫ (λ_ X).hom ≫ (ρ_ X).inv =
    (𝟙_ C) ◁ t.app X ≫ (λ_ X).hom ≫ (ρ_ X).inv at equal
  let := (isTensorInvertible_unit (C := C)).isEquivalence_tensorLeft
  exact (tensorLeft (𝟙_ C)).map_injective ((cancel_mono ((λ_ X).hom ≫ (ρ_ X).inv)).mp equal)

theorem eq_of_centralUnit_iso (s t : TensorIdentityAut C)
    (e : s.centralUnit ≅ t.centralUnit) : s = t := by
  apply eq_of_centralUnit_hom (k := k) e.hom
  intro eq
  apply scalar.id_ne_zero
  have t := congrArg Center.Hom.f e.hom_inv_id
  rw [Center.comp_f,eq,Limits.zero_comp] at t
  exact t.symm

end Scalars
end CatLib.TensorIdentityAut

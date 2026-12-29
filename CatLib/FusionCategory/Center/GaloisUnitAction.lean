/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 21:22:42 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.FusionCategory.Center.GaloisUnit
public import CatLib.FusionCategory.Center.UnitCharacter

/-! # Galois ratios on simple fusion channels -/

@[expose] public section
noncomputable section
namespace CatLib.InducedUnit
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
open FusionCenter SelfDualSphericalization
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [FusionCategory ℂ C]

private theorem unitAction_scalar (p : PivotalStructure C) {Z : Center C} (e : Z.1 ≅ 𝟙_ C)
    (X : C) [Simple X] {x : ℂ} (val : transfer p X Z e.hom = x • e.hom) :
    (unitAction e X).hom = (x / pivotalDimension ℂ p X) • 𝟙 X := by
  obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id ℂ (unitAction e X).hom
  have trace := unitAction_trace p e X
  rw [val, Linear.comp_smul, Iso.inv_hom_id, ← hc, Linear.smul_comp, Category.id_comp] at trace
  let u := TensorCategory.unitEndEquiv (k := ℂ) (C := C)
  have s : u x = leftQuantumTrace (c • p.iso.hom.app X) := by
    change algebraMap ℂ (End (𝟙_ C)) x = _
    rw [Algebra.algebraMap_eq_smul_one]
    exact End.ext trace
  have eq : x = c * pivotalDimension ℂ p X := by
    have v := congrArg u.symm s
    rw [AlgEquiv.symm_apply_apply] at v
    change x = quantumDimensionLinear ℂ X (c • p.iso.hom.app X) at v
    simpa only [map_smul, smul_eq_mul, quantumDimensionLinear_apply, quantumDimension,
      pivotalDimension, PivotalStructure.dim] using v
  have nz : pivotalDimension ℂ p X ≠ 0 := simple_quantumDimension_ne_zero ℂ (X := X) (p.iso.app X)
  rw [← hc, eq, mul_div_cancel_right₀ _ nz]

/-- On a line over the tensor unit, the ratio of its transfer value
to the pivotal dimension is multiplicative on every fusion channel. -/
theorem unit_ratio_on_channel (p : PivotalStructure C) {Z : Center C} (e : Z.1 ≅ 𝟙_ C)
    (v : C → ℂ) (val : ∀ A : C, transfer p A Z e.hom = v A • e.hom)
    (X Y L : C) [Simple X] [Simple Y] [Simple L] (nz : fusionMultiplicity ℂ X Y L ≠ 0) :
    let q (A : C) := v A / pivotalDimension ℂ p A
    q L = q X * q Y := by
  intro q
  obtain ⟨f, nf⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (Nat.pos_of_ne_zero nz)
  have scalar (A : C) [Simple A] : (unitAction e A).hom = q A • 𝟙 A :=
    unitAction_scalar p e A (val A)
  have h := (unitAction_naturality e f).symm
  rw [unitAction_tensor, scalar L, scalar X, scalar Y, tensorHom_def] at h
  simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
    Linear.comp_smul, id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id,
    smul_smul] at h
  simpa only [mul_comm (q X) (q Y)] using smul_left_injective ℂ nf h

variable [Fintype (SimpleClass C)] [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]

/-- If σ fixes the global Frobenius–Perron dimension, the ratios σ(d)/d
multiply on every nonzero simple tensor channel individually. -/
theorem galois_ratio_on_channel_of_fixed_fp (p : PivotalStructure C) (hs : p.IsSpherical)
    (σ : ℂ ≃+* ℂ)
    (fixD : σ (fusionGlobalFPDim (C := C) ℂ : ℂ) = (fusionGlobalFPDim (C := C) ℂ : ℂ))
    (X Y L : C) [Simple X] [Simple Y] [Simple L] (nz : fusionMultiplicity ℂ X Y L ≠ 0) :
    let q (A : C) := σ (pivotalDimension ℂ p A) / pivotalDimension ℂ p A
    q L = q X * q Y := by
  obtain ⟨b, e, val⟩ := exists_galois_unit_of_fixed_fp p hs σ fixD
  exact unit_ratio_on_channel p e _ val X Y L nz

theorem galois_ratio_on_channel (p : PivotalStructure C) (hs : p.IsSpherical)
    (sd : SelfDualSimples C) (σ : ℂ ≃+* ℂ)
    (fixD : σ (fusionGlobalFPDim (C := C) ℂ : ℂ) = (fusionGlobalFPDim (C := C) ℂ : ℂ))
    (X Y L : C) [Simple X] [Simple Y] [Simple L] (nz : fusionMultiplicity ℂ X Y L ≠ 0) :
    let q (A : C) := σ (pivotalDimension ℂ p A) / pivotalDimension ℂ p A
    q L = q X * q Y := by
  have _ := sd
  exact galois_ratio_on_channel_of_fixed_fp p hs σ fixD X Y L nz

end CatLib.InducedUnit

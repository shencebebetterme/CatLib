/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:05:25 +08:00
-/
module

public import CatLib.Modular.WZW.Balancing
public import CatLib.Modular.HopfLinkCharacters
public import CatLib.TensorCategory.Ribbon.Hierarchy

/-! # Recognizing WZW modularity from a ribbon fusion category

Given a labelling of the simples, it suffices to check the twists,
dimensions and dimensions of the three-point spaces. Categorical and
WZW balancing give the scaled Hopf-link matrix in the same order.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable (t : DynkinType) (k : ℕ)
  {C : Type*} [Category* C] [RibbonFusionCategory ℂ C]
  (e : Weight t k ≃ SimpleClass C) (V : Weight t k → C)
  (p : ∀ a, (e a).rep ≅ V a)

variable (tw : ∀ a, (RibbonCategory.ribbon (C := C)).θ.hom.app (V a) = a.twist • 𝟙 (V a))
  (dim : ∀ a, ((RibbonCategory.ribbon (C := C)).trace (𝟙 (V a))).asHom = (a.qdim : ℂ) • 𝟙 (𝟙_ C))
  (mult : ∀ a b c, (Module.finrank ℂ (V c ⟶ V a ⊗ V b) : ℂ) = t.verlinde k a b c)

include p tw dim mult

/-- The vacuum scale converts the categorical Hopf links into the
Kac–Peterson matrix, independently of the chosen representatives. -/
theorem normalizedS_of_multiplicity :
    t.normalizedS k (Weight.vacuum t k) (Weight.vacuum t k) •
      ((RibbonCategory.ribbon (C := C)).sMatrix ℂ).submatrix e e = t.normalizedS k := by
  let := Fintype.ofEquiv (Weight t k) e
  let r := RibbonCategory.ribbon (C := C)
  have ht (a) : twistScalar ℂ r (e a) = a.twist := by
    have h : (p a).hom ≫ r.θ.hom.app (V a) = r.θ.hom.app (e a).rep ≫ (p a).hom :=
      r.θ.hom.naturality (p a).hom
    erw [tw, ← twistScalar_smul_id ℂ r (e a), Linear.smul_comp, Linear.comp_smul,
      Category.comp_id, Category.id_comp] at h
    exact smul_left_injective ℂ (show (p a).hom ≠ 0 by
      intro h0
      apply id_nonzero (e a).rep
      rw [← (p a).hom_inv_id, h0, Limits.zero_comp]) h.symm
  have hd (a) : ribbonTrace ℂ r (e a).rep (𝟙 _) = (a.qdim : ℂ) := by
    let E := TensorCategory.unitEndEquiv (k := ℂ) (C := C)
    change E.symm (r.trace _) = _
    have h := r.trace_conjugate (p a) (𝟙 _)
    rw [Category.id_comp, Iso.inv_hom_id] at h
    rw [← h, E.symm_apply_eq]
    exact End.ext (dim a)
  have hm (a b c) : (fusionMultiplicity ℂ (e a).rep (e b).rep (e c).rep : ℂ) =
      t.verlinde k a b c := by
    rw [fusionMultiplicity, (Linear.homCongr ℂ (p c) (p a ⊗ᵢ p b)).finrank_eq, mult]
  ext a b
  have h := sMatrix_balancing_sum r (e a) (e b)
  rw [← Equiv.sum_comp e] at h
  simp_rw [ht, hm, hd] at h
  rw [Matrix.smul_apply, Matrix.submatrix_apply, smul_eq_mul]
  apply mul_left_cancel₀ (mul_ne_zero a.twist_ne_zero b.twist_ne_zero)
  rw [mul_left_comm, h, t.balancing, mul_right_comm]

/-- Nonsingularity follows from the all-type Fourier orthogonality theorem. -/
theorem isModular_of_multiplicity : (RibbonCategory.ribbon (C := C)).IsModular ℂ := by
  let : Finite (SimpleClass C) := Finite.of_equiv _ e
  let := Fintype.ofFinite (SimpleClass C)
  have nz := ((Matrix.isUnit_iff_isUnit_det _).mp (t.normalizedS_isUnit k)).ne_zero
  rw [← t.normalizedS_of_multiplicity k e V p tw dim mult, Matrix.det_smul,
    Matrix.det_submatrix_equiv_self] at nz
  exact right_ne_zero_of_mul nz

/-- The resulting modular category has its original ribbon structure. -/
@[instance_reducible] def modularOfMultiplicity : ModularTensorCategory ℂ C :=
  ModularFusionCategory.ofModular ℂ (t.isModular_of_multiplicity k e V p tw dim mult)

end CatLib.WZW.DynkinType

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 17:02:46 +08:00
-/
module

public import CatLib.Modular.WZW.Verlinde
public import CatLib.Modular.VerlindeOver
public import CatLib.Modular.AlgebraicGaussSums

/-! # The WZW structure constants as tensor multiplicities

A ribbon fusion category with a vacuum-preserving labelling and the
scaled Hopf-link formula realizes the WZW character basis. This gives
the actual ranks of the intertwiner spaces, positivity, quantum dimensions
and dual labels.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable (t : DynkinType) (k : ℕ)
  {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
  (r : RibbonStructure C) (e : Weight t k ≃ SimpleClass C)
  (unit : e (Weight.vacuum t k) = fusionUnitClass ℂ)
  (s : ℂ) (link : ∀ i j, s * r.sMatrix ℂ (e i) (e j) = t.normalizedS k i j)

include unit link

/-- Dividing a Hopf-link row by the dimension of its fixed label gives
the corresponding character of the WZW basis. -/
theorem characterBasis_categorical (i x : Weight t k) :
    t.characterBasis k i x =
      r.sMatrix ℂ (e x) (e i) / ribbonSimpleDimensionOver ℂ r (e x) := by
  have hs : s ≠ 0 := left_ne_zero_of_mul
    ((link (Weight.vacuum t k) x).symm ▸ t.normalizedS_vacuum_ne_zero k x :
      s * r.sMatrix ℂ (e (Weight.vacuum t k)) (e x) ≠ 0)
  rw [t.characterBasis_apply, t.character_alcove, ← link, ← link, unit,
    sMatrix_vacuum_over, mul_div_mul_left _ _ hs, r.sMatrix_comm ℂ]

/-- The categorical dimensions agree with the Weyl sine product. -/
theorem categorical_qdim (i : Weight t k) :
    ribbonSimpleDimensionOver ℂ r (e i) = (i.qdim : ℂ) := by
  have h := t.characterBasis_categorical k r e unit s link i (Weight.vacuum t k)
  rw [t.characterBasis_apply, t.character_qdim, unit, sMatrix_vacuum_over,
    ribbonDimension_vacuum_over, div_one] at h
  exact h.symm

/-- The Hopf-link characters multiply by the actual tensor multiplicities. -/
theorem categorical_product (i j : Weight t k) :
    t.characterBasis k i * t.characterBasis k j =
      ∑ l, (fusionMultiplicity ℂ (e i).rep (e j).rep (e l).rep : ℂ) • t.characterBasis k l := by
  let := Fintype.ofEquiv (Weight t k) e
  funext x
  simp only [Pi.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    t.characterBasis_categorical k r e unit s link]
  rw [div_mul_div_comm, sMatrix_product_over, Finset.sum_div]
  have nz := ribbonSimpleDimensionOver_ne_zero ℂ r (e x)
  refine Fintype.sum_equiv e.symm _ _ fun l => ?_
  rw [e.apply_symm_apply]
  field_simp

/-- The complex Verlinde coefficient is the rank of the simple
intertwiner space. No nonnegativity assumption on the sum is required. -/
theorem categorical_verlinde (i j l : Weight t k) :
    t.verlinde k i j l =
      (fusionMultiplicity ℂ (e i).rep (e j).rep (e l).rep : ℂ) := by
  rw [verlinde, t.categorical_product k r e unit s link, Module.Basis.repr_sum_self]

/-- The categorical dual of a simple is the charge-conjugate WZW label. -/
theorem categorical_charge (i : Weight t k) :
    e (t.charge k i) = fusionDualClass ℂ (e i) := by
  let := Fintype.ofEquiv (Weight t k) e
  have h := t.categorical_verlinde k r e unit s link (t.charge k i) i (Weight.vacuum t k)
  rw [t.verlinde_unit, t.charge_charge, ite_eq_left rfl, unit] at h
  by_contra ne
  have g := fusionMultiplicity_unit ℂ (e (t.charge k i)) (e i)
  rw [ite_eq_right ne, Int.natCast_eq_zero] at g
  rw [g, Nat.cast_zero] at h
  exact one_ne_zero h

end CatLib.WZW.DynkinType

/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The centralizer of an invertible object of order two in a non-degenerate category.
-/
public import CatLib.CategoryTheory.ConstMonoidal
public import CatLib.FusionCategory.ModularExtension.Laws
public import CatLib.TensorCategory.GradingFPdim
public import CatLib.FusionCategory.Pointed.Braided.MugerCentre
public import CatLib.TensorCategory.UnitPairing
public import CatLib.Models.GradedVec.Scalar.SVecBridge
public import CatLib.TensorCategory.WeaklyIntegralGrading
public import CatLib.TensorCategory.Module.AlgebraTensor
public import CatLib.TensorCategory.LocalModule.Braided
public import CatLib.CategoryTheory.Monoidal.Centralizer.Subcategory
public import Mathlib.Algebra.CharP.CharAndCard
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.Group.Units.Equiv
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.CategoryTheory.Monoidal.Action.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum.Prime

@[expose] public section
open CatLib
/-! # The centralizer of a fermion -/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

namespace CatLib.TensorCategory

section Half

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [AdmitsFusion k C]

/-- **The centralizer of an object of order two.** In a braided fusion category with trivial
Müger centre let `g` be an object with `g ⊗ g ≅ 𝟙` that is not the unit, and `P` a fusion
subcategory whose simple objects are those centralizing `g`.  Then the dimension of the
category is twice that of `P`. -/
theorem FPdimCat_eq_two_mul_of_centralizes (hC : HasTrivialMugerCenter C) {g : C}
    (e : g ⊗ g ≅ 𝟙_ C) (hg : IsEmpty (g ≅ 𝟙_ C)) (P : ObjectProperty C) [IsThickMonoidal P]
    [AdmitsFusion k P.FullSubcategory]
    (hP : ∀ X : C, Simple X → (P X ↔ Centralizes X g)) :
    fusionGlobalFPDim (C := C) k = 2 * fusionGlobalFPDim (C := P.FullSubcategory) k := by
  classical
  have := AdmitsMultitensor.monoidalPreadditive (k := k) (C := C)
  have := AdmitsMultitensor.monoidalLinear (k := k) (C := C)
  have := AdmitsLocallyFinite.hasKernels k C
  have := fun X Y : C => AdmitsLocallyFinite.finite_hom (k := k) X Y
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_admits k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have h1 : Simple (𝟙_ C) := AdmitsTensor.simple_unit k C
  have hgs : Simple g := CatLib.IsTensorInvertible.simple ⟨_, ⟨e⟩, ⟨e⟩⟩
  have : (tensorLeft g).IsEquivalence := CatLib.IsTensorInvertible.isEquivalence_tensorLeft ⟨_, ⟨e⟩, ⟨e⟩⟩
  have hsimple : ∀ a : SimpleClass C, Simple (g ⊗ a.rep) := fun a =>
    (simple_obj_iff (tensorLeft g) a.rep).2 inferInstance
  have hne : ∀ a : SimpleClass C, 𝟙 (g ⊗ a.rep) ≠ 0 := fun a => have := hsimple a; id_nonzero _
  have hex : ∀ a : SimpleClass C, ∃ c : k,
      (β_ g a.rep).hom ≫ (β_ a.rep g).hom = c • 𝟙 (g ⊗ a.rep) := fun a =>
    AdmitsLocallyFinite.exists_eq_smul_id_of_simple k _ (hsimple a) _
  choose m hm using hex
  have hsymm : ∀ a, (β_ a.rep g).hom ≫ (β_ g a.rep).hom = m a • 𝟙 (a.rep ⊗ g) := fun a => by
    rw [← cancel_epi (β_ g a.rep).hom, reassoc_of% (hm a), Linear.smul_comp, Category.id_comp,
      Linear.comp_smul, Category.comp_id]
  have hsq : ∀ a, m a * m a = 1 := fun a => by
    have h2 := doubleBraiding_tensor_right_of_smul (hsymm a) (hsymm a)
    have h3 : (β_ a.rep (g ⊗ g)).hom ≫ (β_ (g ⊗ g) a.rep).hom = 𝟙 _ :=
      (Centralizes.unit_right a.rep).of_iso_right e.symm
    rw [h3] at h2
    have h5 : 𝟙 (a.rep ⊗ (g ⊗ g)) ≠ 0 := fun h0 => by
      apply SimpleClass.id_out_ne_zero a
      let i : a.rep ⊗ (g ⊗ g) ≅ a.rep := whiskerLeftIso a.rep e ≪≫ ρ_ a.rep
      rw [← i.inv_hom_id, ← Category.id_comp i.hom, h0, zero_comp, comp_zero]
    have h4 : (m a * m a - 1) • 𝟙 (a.rep ⊗ (g ⊗ g)) = 0 := by
      rw [sub_smul, ← h2, one_smul, sub_self]
    exact sub_eq_zero.1 ((smul_eq_zero.1 h4).resolve_right h5)
  have := AdmitsMultifusion.toHasSimpleBiproducts k (C := C)
  have hmul : ∀ x y z : SimpleClass C, fusionMultiplicity k x.rep y.rep z.rep ≠ 0 →
      m z = m x * m y := fun x y z hz => by
    have := Module.nontrivial_of_finrank_pos (Nat.pos_of_ne_zero hz)
    obtain ⟨f, hf⟩ := exists_ne (0 : z.rep ⟶ x.rep ⊗ y.rep)
    obtain ⟨r, hr⟩ := HasSimpleBiproduct.exists_comp_eq_id
      (CatLib.HasSimpleBiproducts.decompose (x.rep ⊗ y.rep)) hf
    have h := doubleBraiding_of_retract_of_smul ⟨f, r, hr⟩
      (doubleBraiding_tensor_right_of_smul (hm x) (hm y))
    rw [hm z] at h
    have h4 : (m z - m x * m y) • 𝟙 (g ⊗ z.rep) = 0 := by rw [sub_smul, h, sub_self]
    exact sub_eq_zero.1 ((smul_eq_zero.1 h4).resolve_right (hne z))
  have hneg : ∀ a, m a ≠ 1 → m a = -1 := fun a ha =>
    ((mul_self_eq_one_iff.1 (hsq a)).resolve_left ha)
  let deg : SimpleClass C → ℤˣ := fun a => if m a = 1 then 1 else -1
  have hdeg : ∀ x y z : SimpleClass C, fusionMultiplicity k x.rep y.rep z.rep ≠ 0 →
      deg z = deg x * deg y := fun x y z hz => by
    have h2 : (-1 : k) ≠ 1 := fun h => two_ne_zero (α := k) (by linear_combination -h)
    by_cases hx : m x = 1 <;> by_cases hy : m y = 1 <;>
      simp [deg, hmul x y z hz, hx, hy, hneg x, hneg y, h2]
  let γ := Grading.ofSimpleClassDegree k deg hdeg
  have hmem : ∀ a, γ.component (deg a) a.rep := fun a c hc => by
    obtain ⟨f, hf⟩ := hc
    change deg c = deg a
    rw [show c = a from by_contra fun hne => hf (SimpleClass.homOrthogonal_out.eq_zero hne f)]
  have hcent : ∀ a, Centralizes a.rep g ↔ m a = 1 := fun a => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h0 : (m a - 1) • 𝟙 (g ⊗ a.rep) = 0 := by
        rw [sub_smul, ← hm a, one_smul, show (β_ g a.rep).hom ≫ (β_ a.rep g).hom = 𝟙 _ from h.symm,
          sub_self]
      exact sub_eq_zero.1 ((smul_eq_zero.1 h0).resolve_right (hne a))
    · exact Centralizes.symm (by rw [centralize_iff, hm a, h, one_smul])
  have hex' : ∃ a, m a ≠ 1 := by
    by_contra hall
    push Not at hall
    have hg' : mugerCenter C g := mugerCenter_of_forall_simple k fun S hS => by
      obtain ⟨a, ⟨i⟩⟩ := SimpleClass.exists_iso_rep S hS
      exact ((hcent a).2 (hall a)).symm.of_iso_right i.symm
    obtain ⟨j⟩ := (hasTrivialMugerCenter_iff_forall_simple k).1 hC g hgs hg'
    exact hg.false j
  have hfaith : γ.IsFaithful := by
    intro s
    rcases Int.units_eq_one_or s with rfl | rfl
    · exact ⟨𝟙_ C, γ.unit_mem, Simple.not_isZero _⟩
    · obtain ⟨a, ha⟩ := hex'
      refine ⟨a.rep, ?_, Simple.not_isZero _⟩
      have h := hmem a
      rwa [show deg a = -1 from ite_eq_right ha] at h
  have hdecd : ∀ a, (P a.rep ↔ deg a = 1) := fun a => by
    rw [hP a.rep inferInstance, hcent]
    by_cases h : m a = 1 <;> simp [deg, h]
  have hS := γ.sum_FPdim_sq_eq_one k hfaith hmem (-1)
  rw [FPdimCat_fullSubcategory k P,
    Finset.sum_congr rfl (fun a _ => if_congr (hdecd a) rfl rfl), two_mul]
  nth_rewrite 2 [← hS]
  rw [← Finset.sum_add_distrib, fusionGlobalFPDim_eq_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rcases Int.units_eq_one_or (deg a) with h | h <;> simp [h]

end Half

end CatLib.TensorCategory

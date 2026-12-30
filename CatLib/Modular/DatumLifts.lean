/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:52:33 +08:00
-/
module

public import CatLib.Modular.DatumComparison
public import CatLib.Modular.LiftEquations

/-! # Algebraic lifting tests for two realizations of an abstract datum

Each label symmetry gives a comparison of the two ribbon matrices and
a tensorator ideal. The proper ideals detect precisely the relabellings
that lift. When one comparison lifts, the liftable relabellings form a
coset of the image of the target ribbon autoequivalences.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModularDatum.Categorification
open CategoryTheory
set_option backward.isDefEq.respectTransparency false

variable {k I : Type*} [Field k] [IsAlgClosed k] [Fintype I] [DecidableEq I]
    {D : ModularDatum k I} {C A B : Type*} [Category* C] [Category* A] [Category* B]
    [BraidedFusionCategory k C] [BraidedFusionCategory k A] [BraidedFusionCategory k B]
    (Q : D.Categorification C) (R : D.Categorification A) (P : D.Categorification B)

/-- Test for an equivalence inducing precisely the prescribed comparison of
labels. For the identity symmetry it compares the two original markings. -/
theorem comparison_iff_proper (σ : D.symmetries) :
    (∃ E : LinearBraidedEquivalence k C A,
      ∀ i, SimpleClass.equivOfEquivalence E.equiv (Q.indices i) = R.indices (σ.val i)) ↔
    (Q.compareBy R σ).liftIdeal ≠ ⊤ :=
  (Q.compareBy_lifts_iff R σ).symm.trans (Q.compareBy R σ).lifts_iff_liftIdeal

/-- An integral mismatch forces the unit ideal, even when the two
coefficients agree after extension of scalars. -/
theorem liftIdeal_eq_top_of_not_integral {σ : D.symmetries}
    (h : σ ∉ D.integralSymmetries) : (Q.compareBy R σ).liftIdeal = ⊤ :=
  not_ne_iff.mp (fun n => h (Q.integral_of_lifts R ((Q.compareBy R σ).lifts_iff_liftIdeal.mpr n)))

/-- Forgetting the labels amounts to testing the finitely many integral
symmetries of the abstract datum. -/
theorem equivalent_iff_proper :
    Q.ribbon.EquivalentOver k R.ribbon ↔
      ∃ σ : D.integralSymmetries, (Q.compareBy R σ.val).liftIdeal ≠ ⊤ := by
  constructor
  · rintro ⟨E, t⟩
    let e := ModularDataEquiv.ofPreservesTwist k Q.ribbon R.ribbon E t
    have h : e.Lifts := ⟨E,t,rfl⟩
    obtain ⟨σ, hσ⟩ := (Q.comparisonEquiv R).surjective e
    have hs : (Q.compareBy R σ).Lifts := by
      change ((Q.comparisonEquiv R) σ).Lifts
      rwa [hσ]
    exact ⟨⟨σ, Q.integral_of_lifts R hs⟩, (Q.compareBy R σ).lifts_iff_liftIdeal.mp hs⟩
  · rintro ⟨σ,h⟩
    exact ((Q.compareBy R σ.val).lifts_iff_liftIdeal.mpr h).equivalent

/-- The induced action of ribbon autoequivalences on the abstract labels. -/
def autoToSymmetries : Q.ribbon.autoSubgroup k →* D.symmetries :=
  Q.symmetryEquiv.symm.toMonoidHom.comp (Q.ribbon.autoToData k)

theorem mem_range_autoToSymmetries (σ : D.symmetries) :
    σ ∈ Q.autoToSymmetries.range ↔ (Q.compareBy Q σ).Lifts := by
  rw [← Q.ribbon.mem_range_autoToData]
  change (∃ a, Q.symmetryEquiv.symm (Q.ribbon.autoToData k a) = σ) ↔
    ∃ a, Q.ribbon.autoToData k a = Q.symmetryEquiv σ
  exact exists_congr fun _ => Q.symmetryEquiv.symm_apply_eq

theorem range_le_integral : Q.autoToSymmetries.range ≤ D.integralSymmetries :=
  fun σ h => Q.integral_of_lifts Q ((Q.mem_range_autoToSymmetries σ).mp h)

theorem ker_autoToSymmetries : Q.autoToSymmetries.ker = (Q.ribbon.autoToData k).ker := by
  ext a
  change Q.symmetryEquiv.symm (Q.ribbon.autoToData k a) = 1 ↔ Q.ribbon.autoToData k a = 1
  rw [Q.symmetryEquiv.symm_apply_eq, map_one]

theorem compareBy_trans (σ δ : D.symmetries) :
    (Q.compareBy R σ).trans (R.compareBy P δ) = Q.compareBy P (δ * σ) := by
  apply ModularDataEquiv.ext
  ext a
  obtain ⟨i,rfl⟩ := Q.indices.surjective a
  change (R.compareBy P δ).labels ((Q.compareBy R σ).labels _) = _
  rw [Q.compareBy_labels, R.compareBy_labels, Q.compareBy_labels]
  rfl

theorem compareBy_symm (σ : D.symmetries) :
    (Q.compareBy R σ).symm = R.compareBy Q σ⁻¹ := by
  apply ModularDataEquiv.ext
  ext a
  obtain ⟨i,rfl⟩ := R.indices.surjective a
  apply (Q.compareBy R σ).labels.injective
  change (Q.compareBy R σ).labels ((Q.compareBy R σ).labels.symm _) = _
  rw [Equiv.apply_symm_apply, R.compareBy_labels, Q.compareBy_labels]
  exact congrArg R.indices (σ.val.apply_symm_apply i).symm

/-- After a first successful comparison, all successful permutations
form a right coset of the image of the target autoequivalences. -/
theorem proper_iff_coset {σ : D.symmetries} (h : (Q.compareBy R σ).liftIdeal ≠ ⊤)
    (δ : D.symmetries) :
    (Q.compareBy R δ).liftIdeal ≠ ⊤ ↔ δ * σ⁻¹ ∈ R.autoToSymmetries.range := by
  have hs := (Q.compareBy R σ).lifts_iff_liftIdeal.mpr h
  rw [← (Q.compareBy R δ).lifts_iff_liftIdeal, R.mem_range_autoToSymmetries]
  constructor
  · intro hd
    rw [← R.compareBy_trans Q R, ← Q.compareBy_symm R]
    exact hs.symm.trans hd
  · intro hd
    have lift := hs.trans hd
    rwa [Q.compareBy_trans, inv_mul_cancel_right] at lift

end CatLib.ModularDatum.Categorification

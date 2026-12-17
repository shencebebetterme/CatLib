/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.FusionRing.Table.Basic
public import CatLib.FusionCategory.Grothendieck.GrothendieckEquiv

/-! # From a fusion category to its numbered Grothendieck table -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory CatLib
open scoped Classical

namespace CatLib

variable (K : Type*) [Field K] {C : Type*} [Category* C] [Abelian C] [Linear K C]
  [MonoidalCategory C] [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory K C]
  [IsAlgClosed K] [Fintype (SimpleClass C)] {n : ℕ} (e : Fin n ≃ SimpleClass C)

/-- The coefficient counts maps from the output simple to the tensor product. -/
def categoryTable : FusionTable n := fun i j k =>
  fusionMultiplicity K (e i).rep (e j).rep (e k).rep

/-- These coefficients give multiplication in the categorical Grothendieck ring. -/
theorem categoryTable_grothendieck_mul (i j : Fin n) :
    GrothendieckRing.of (e i).rep * GrothendieckRing.of (e j).rep =
    ∑ k, (categoryTable K e i j k : ℤ) • GrothendieckRing.of (e k).rep := by
  rw [← GrothendieckRing.of_tensor, GrothendieckRing.of_eq_sum_simples K]
  exact (Equiv.sum_comp e (fun a => (Module.finrank K (a.rep ⟶ (e i).rep ⊗ (e j).rep) : ℤ) •
    GrothendieckRing.of a.rep)).symm

/-- Numbering the simple classes transports the fusion identities without any restriction on rank. -/
theorem categoryTable_laws :
    (categoryTable K e).Laws (e.symm (fusionUnitClass K))
      (fun i => e.symm (fusionDualClass K (e i))) := by
  let t := categoryTable K e
  let u := e.symm (fusionUnitClass K)
  let d := fun i => e.symm (fusionDualClass K (e i))
  change t.Laws u d
  have inv (i) : d (d i) = i := by simp [d, fusionDualClass_involutive K _]
  have pairing (i j) : t i j u = if d i = j then 1 else 0 := by
    have h := fusionMultiplicity_unit K (e i) (e j)
    have iff' : e i = fusionDualClass K (e j) ↔ d i = j := by
      constructor
      · intro hij
        simp [d, hij, fusionDualClass_involutive K _]
      · rintro rfl
        simp [d, fusionDualClass_involutive K _]
    rw [iff'] at h
    simp only [t, categoryTable, u, Equiv.apply_symm_apply]
    by_cases h₁ : d i = j <;> simp [h₁] at h ⊢ <;> omega
  have assoc (i j k l) : ∑ a, t i j a * t a k l = ∑ a, t j k a * t i a l := by
    have h := congrArg (fun M : Matrix (SimpleClass C) (SimpleClass C) ℕ => M (e l) (e k))
      (fusionMatrix_mul_eq_sum K (e i).rep (e j).rep)
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply] at h
    simp only [nsmul_eq_mul] at h
    unfold t categoryTable
    rw [Equiv.sum_comp e (fun a => fusionMultiplicity K (e i).rep (e j).rep a.rep *
      fusionMultiplicity K a.rep (e k).rep (e l).rep),
      Equiv.sum_comp e (fun a => fusionMultiplicity K (e j).rep (e k).rep a.rep *
      fusionMultiplicity K (e i).rep a.rep (e l).rep)]
    exact h.symm.trans (Finset.sum_congr rfl fun _ _ => Nat.mul_comm _ _)
  refine ⟨?_, ?_, inv, pairing, ?_, assoc⟩
  · intro i k
    have h := congrArg (fun M : Matrix (SimpleClass C) (SimpleClass C) ℤ => M (e k) (e i))
      (simpleFusionMatrix_unit (C := C) K)
    simp only [Matrix.one_apply, Equiv.apply_eq_iff_eq] at h
    simp only [t, categoryTable, u, Equiv.apply_symm_apply]
    change (fusionMultiplicity K _ _ _ : ℤ) = _ at h
    by_cases hik : i = k <;> simp [hik, Ne.symm, eq_comm] at h ⊢ <;> omega
  · intro i k
    have h := simpleFusionMatrix_unitColumn K (e i) (e k)
    simp only [Equiv.apply_eq_iff_eq] at h
    simp only [t, categoryTable, u, Equiv.apply_symm_apply]
    change (fusionMultiplicity K _ _ _ : ℤ) = _ at h
    by_cases hik : i = k <;> simp [hik, Ne.symm, eq_comm] at h ⊢ <;> omega
  · intro i j k
    have cycle := assoc i j (d k) u
    have inj : Function.Injective d := (show Function.Involutive d from inv).injective
    simp [pairing, inj.eq_iff] at cycle
    have tr := congrArg (fun M : Matrix (SimpleClass C) (SimpleClass C) ℤ => M (e (d k)) (e (d i)))
      (simpleFusionMatrix_dual K (e j))
    change (fusionMultiplicity K _ _ _ : ℤ) = (fusionMultiplicity K _ _ _ : ℤ) at tr
    have tr' : t (d j) (d i) (d k) = t j (d k) (d i) := by
      simpa [t, d, categoryTable] using (Int.natCast_inj.mp tr)
    exact cycle.trans tr'.symm

end CatLib

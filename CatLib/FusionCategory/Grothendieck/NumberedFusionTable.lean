/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.TensorCategory.FusionSubcategory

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

/-- The unnumbered coefficient counts maps from the output simple
to the tensor product. -/
abbrev categoryRule (C : Type*) [Category* C] [Abelian C] [Linear K C] [MonoidalCategory C]
    (i j k : SimpleClass C) : ℕ :=
  fusionMultiplicity K i.rep j.rep k.rep

/-- The fusion system on simple classes with CatLib's unit and dual labels. -/
theorem categoryFusionSystem [DecidableEq (SimpleClass C)] :
    FusionClosure.IsFusionSystem (categoryRule K C) (fusionUnitClass K) (fusionDualClass K) := by
  let := AdmitsFusion.ofExisting K C
  rw [← show SimpleClass.dual K = fusionDualClass (C := C) K from
    funext (SimpleClass.dual_eq_fusionDualClass K)]
  exact SimpleClass.isFusionSystem_of_split K
    (AdmitsLocallyFinite.exists_eq_smul_id_of_simple K)

/-- The table is the same rule expressed in numbered labels. -/
def categoryTable : FusionTable n := fun i j k =>
  fusionMultiplicity K (e i).rep (e j).rep (e k).rep

omit [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory K C] [IsAlgClosed K]
  [Fintype (SimpleClass C)] in
theorem categoryTable_relabels : FusionTable.Relabels (categoryTable K e) (categoryRule K C) :=
  FusionTable.relabels_reindex (categoryRule K C) e

/-- These coefficients give multiplication in the categorical Grothendieck ring. -/
theorem categoryTable_grothendieck_mul (i j : Fin n) :
    GrothendieckRing.of (e i).rep * GrothendieckRing.of (e j).rep =
    ∑ k, (categoryTable K e i j k : ℤ) • GrothendieckRing.of (e k).rep := by
  rw [← GrothendieckRing.of_tensor, GrothendieckRing.of_eq_sum_simples K]
  exact (Equiv.sum_comp e (fun a => (Module.finrank K (a.rep ⟶ (e i).rep ⊗ (e j).rep) : ℤ) •
    GrothendieckRing.of a.rep)).symm

/-- Numbering a fusion system transports the fusion identities without
any restriction on rank. -/
theorem FusionTable.laws_reindex {I : Type*} [Fintype I] [DecidableEq I]
    {N : I → I → I → ℕ} {one : I} {dual : I → I}
    (h : FusionClosure.IsFusionSystem N one dual) (f : Fin n ≃ I) :
    FusionTable.Laws (FusionTable.reindex N f) (f.symm one) (fun i => f.symm (dual (f i))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i k
    simp [FusionTable.reindex, h.one_left]
  · intro i k
    simp [FusionTable.reindex, h.one_right]
  · intro i
    simp [h.dual_dual]
  · intro i j
    unfold FusionTable.reindex
    rw [f.apply_symm_apply, h.dual_one]
    exact if_congr (f.eq_symm_apply.symm.trans eq_comm) rfl rfl
  · intro i j k
    have hinj := (show Function.Involutive dual from h.dual_dual).injective
    have cycle := h.assoc (f i) (f j) (dual (f k)) one
    simp [h.dual_one, hinj.eq_iff] at cycle
    simpa [FusionTable.reindex, h.frobenius] using cycle
  · intro i j k l
    unfold FusionTable.reindex
    rw [Equiv.sum_comp f (fun a => N (f i) (f j) a * N a (f k) (f l)),
      Equiv.sum_comp f (fun a => N (f j) (f k) a * N (f i) a (f l))]
    exact h.assoc _ _ _ _

theorem categoryTable_laws :
    (categoryTable K e).Laws (e.symm (fusionUnitClass K))
      (fun i => e.symm (fusionDualClass K (e i))) :=
  FusionTable.laws_reindex (categoryFusionSystem K) e

end CatLib

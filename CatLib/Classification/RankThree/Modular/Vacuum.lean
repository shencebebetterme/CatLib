/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:27:25 +08:00
-/
module

public import CatLib.Modular.UnmarkedData
public import CatLib.Modular.MugerNondegeneracy

/-! # The unmarked S and T matrices determine the vacuum through rank three

A nonidentity self-inverse simple of trivial twist must move a second
pair of labels. Otherwise balancing makes it transparent. This requires
at least four labels.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {C D : Type*} [Category* C] [Category* D]
  [BraidedFusionCategory ℂ C] [BraidedFusionCategory ℂ D]
  {r : RibbonStructure C} {s : RibbonStructure D}
local notation "u" => fusionUnitClass (C := C) ℂ

/-- A nontrivial translation needs at least two orbits of length two. -/
theorem RibbonStructure.four_le_of_translation (hr : r.IsModular ℂ)
    (x : SimpleClass C) (hx : Nonempty (x.rep ⊗ x.rep ≅ 𝟙_ C))
    (ht : twistScalar ℂ r x = 1) (ne : x ≠ u) :
    4 ≤ Nat.card (SimpleClass C) := by
  let := SimpleClass.fintype ℂ C
  let P := tensorSimplePerm x.rep hx.some
  have one : P u = x := RibbonStructure.tensorSimplePerm_unit x hx
  have two : P x = u := by rw [← one]; exact P.symm_apply_apply _
  have move : ∃ i : SimpleClass C, twistScalar ℂ r (P i) ≠ twistScalar ℂ r i := by
    by_contra! h
    apply ne
    apply (isMugerNondegenerate_iff ℂ).mp (r.isModular_iff_isMugerNondegenerate.mp hr)
    intro i
    have htens : r.θ.hom.app (x.rep ⊗ i.rep) = r.θ.hom.app x.rep ⊗ₘ r.θ.hom.app i.rep := by
      rw [← twistScalar_smul_id ℂ r x,ht,one_smul,← twistScalar_smul_id ℂ r i]
      erw [id_tensorHom,MonoidalLinear.whiskerLeft_smul,whiskerLeft_id]
      apply scalarTwist_iso r (tensorSimplePermRep x.rep hx.some i).symm
      exact (twistScalar_smul_id ℂ r (P i)).symm.trans (by rw [h])
    apply (cancel_mono (r.θ.hom.app x.rep ⊗ₘ r.θ.hom.app i.rep)).mp
    rw [← r.tensor,htens,Category.id_comp]
  obtain ⟨i,h⟩ := move
  have a : i ≠ u := by rintro rfl; exact h (by rw [one,ht,twistScalar_vacuum_over])
  have b : i ≠ x := by rintro rfl; exact h (by rw [two,ht,twistScalar_vacuum_over])
  have c : P i ≠ u := fun z => b (P.injective (z.trans two.symm))
  have d : P i ≠ x := fun z => a (P.injective (z.trans one.symm))
  have f : P i ≠ i := fun z => h (congrArg (twistScalar ℂ r) z)
  rw [Nat.card_eq_fintype_card]
  have n := Finset.card_le_univ ({P i,i,x,u} : Finset (SimpleClass C))
  simpa [a,b,c,d,f,ne] using n

/-- In ranks at most three the given permutation already preserves
the vacuum without any positivity assumption. -/
theorem SMatrixEquiv.unit_of_rank_le_three (hr : r.IsModular ℂ) (hs : s.IsModular ℂ)
    (hc : Nat.card (SimpleClass C) ≤ 3) (e : SimpleClass C ≃ SimpleClass D)
    (a : ∀ i j, r.sMatrix ℂ i j = s.sMatrix ℂ (e i) (e j))
    (t : ∀ i, twistScalar ℂ r i = twistScalar ℂ s (e i)) :
    e u = fusionUnitClass ℂ := by
  by_contra ne
  have h := RibbonStructure.four_le_of_translation hs (e u) (vacuum_square hr hs e a)
    ((t u).symm.trans (twistScalar_vacuum_over ℂ r)) ne
  rw [Nat.card_congr e] at hc
  omega

theorem haveSameModularData_iff_of_rank_le_three (hr : r.IsModular ℂ) (hs : s.IsModular ℂ)
    (hc : Nat.card (SimpleClass C) ≤ 3) :
    TensorCategory.HaveSameModularData ℂ r.θ s.θ ↔ Nonempty (ModularDataEquiv ℂ r s) := by
  constructor
  · rintro ⟨_,_,e,a,t⟩
    have A : ∀ i j, r.sMatrix ℂ i j = s.sMatrix ℂ (e i) (e j) := fun i j => (a i j).symm
    have T : ∀ i, twistScalar ℂ r i = twistScalar ℂ s (e i) := fun i => (t i).symm
    exact ⟨⟨⟨e,SMatrixEquiv.unit_of_rank_le_three hr hs hc e A T,A⟩,T⟩⟩
  · rintro ⟨e⟩
    exact e.haveSameModularData

end CatLib

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Restriction.RankFour
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Restriction.EightColumns
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Restriction.Exceptional
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.DualRings

/-! # Invertible objects in Table 1

The count is obtained for the actual partner of each indecomposable
semisimple module, with no dimension list assumed.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.HeckeCenter
open CategoryTheory MonoidalCategory Actions Matrix
open scoped Classical goldenRatio
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000
universe u

variable {C : Type u} [Category.{0} C] [FusionCategory ℂ C] (H : HeckeRules C)
    (h : HeckeCenter C) (M : SemisimpleModuleModel.{u} ℂ C)

include H in
theorem partner_label (k : Fin 9)
    (hr : Nat.card (SimpleClass M.carrier) = heckeRank (fixedList k)) :
    (h.partner M).m = fixedList k :=
  heckeRank_injective (h.partner M).fixed (isFixed_iff.mpr ⟨k,rfl⟩)
    ((h.heckeRank_partner H M).trans hr)

include H h in
theorem partner_four (hr : Nat.card (SimpleClass M.carrier) = 4) :
    ∃ e, Row.r4.Realizes (C := M.partner.carrier) e := by
  let := SimpleClass.fintype ℂ M.partner.carrier
  obtain ⟨r,hr',_⟩ := H.existsUnique_lift M
  have a : r = .r4 := by
    obtain ⟨f,_⟩ := hr'
    have n := ((Nat.card_congr f.symm).trans (Nat.card_fin _)).symm.trans hr
    exact (show ∀ r : Model, r.rank = 4 → r = .r4 by intro r; cases r <;> decide) r n
  subst r
  obtain ⟨F,nn,gram,d⟩ := H.evaluation hr'
  exact RankFour.realizes (h.partner M)
    (h.partner_label H M 1 (hr.trans (rank_table 1).1.symm)) F nn gram d

include H h in
/-- At module ranks 4 and 16 the partner has two invertibles. At all other
possible module ranks the tensor unit is its only invertible simple. -/
theorem partner_invertibles :
    Nat.card {j : SimpleClass M.partner.carrier // IsTensorInvertible j.rep} =
      if Nat.card (SimpleClass M.carrier) = 4 ∨ Nat.card (SimpleClass M.carrier) = 16
      then 2 else 1 := by
  let := SimpleClass.fintype ℂ M.partner.carrier
  obtain ⟨r,hr,_⟩ := H.existsUnique_lift M
  have n : Nat.card (SimpleClass M.carrier) = r.rank := by
    obtain ⟨f,_⟩ := hr
    exact (Nat.card_congr f.symm).trans (Nat.card_fin _)
  rw [n]
  by_cases a : r.rank = 2
  · obtain ⟨e,_,w⟩ := (h.partner M).exceptional_dims
      (h.partner_label H M 0 ((n.trans a).trans (rank_table 0).1.symm))
    rw [a]; exact Row.card_invertibles w
  by_cases b : r.rank = 4
  · obtain ⟨e,w⟩ := h.partner_four H M (n.trans b)
    rw [b]; exact Row.card_invertibles w
  have c : r.rank ≠ 6 := fun t => h.rank_ne_six H M (n.trans t)
  by_cases d : r.rank = 8
  · obtain ⟨e,_,w,_⟩ := (h.partner M).eight_columns
      (h.partner_label H M 3 ((n.trans d).trans (rank_table 3).1.symm))
    rw [d]; exact Row.card_invertibles w
  obtain ⟨F,nn,gram,dim⟩ := H.evaluation hr
  let P (j : SimpleClass M.partner.carrier) := IsTensorInvertible j.rep
  have unit (j) : P j ↔ ∃ i, r.triple.height i = 0 ∧ Evaluation.Single F i j := by
    rw [← Evaluation.unit_iff F nn, ← dim]
    refine ⟨fusionFPDim_rep_of_invertible ℂ j,fun e => tensorInvertible_of_fusionFPDim_sq ℂ _ ?_⟩
    rw [e,one_pow]
  by_cases e : r.rank = 16
  · rw [ite_eq_left (.inr e)]
    exact Evaluation.sixteen F nn gram P unit e
  rw [ite_eq_right (not_or.mpr ⟨b,e⟩)]
  refine Evaluation.one F nn gram P unit ?_ ?_
  · cases r <;> simp [Model.rank] at *
  · refine ⟨fusionUnitClass ℂ, tensorInvertible_of_fusionFPDim_sq ℂ _ ?_⟩
    rw [fusionFPDim_iso ℂ (fusionUnitClassRepIso ℂ),fusionFPDim_unit,one_pow]

end CatLib.MoritaClassification.HeckeCenter

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Restriction.RankTen
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Restriction.RankTwelve
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Restriction.RankSixteen
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Restriction.RegularColumns

/-! # Proposition 10.1 for the actual Morita partners

The central restriction columns determine the dual dimension lists for
module ranks 2, 8 and 24. Ranks 10, 12 and 16 follow by evaluating simple
module endofunctors at the chosen minimum. Rank 4 uses both calculations.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.HeckeCenter
open CategoryTheory MonoidalCategory Actions
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

universe u
variable {C : Type u} [Category.{0} C] [FusionCategory ℂ C] (H : HeckeRules C)
    (h : HeckeCenter C) (M : SemisimpleModuleModel.{u} ℂ C)

include H h in
/-- Each module rank determines all the simple dimensions of the partner. -/
theorem partner_profile (r : Row) (hr : Nat.card (SimpleClass M.carrier) = r.moduleRank) :
    ∃ e, r.Realizes (C := M.partner.carrier) e := by
  let := SimpleClass.fintype ℂ M.partner.carrier
  obtain ⟨s,lift,_⟩ := H.existsUnique_lift M
  have n : s.rank = r.moduleRank := by
    obtain ⟨f,_⟩ := lift
    exact ((Nat.card_congr f.symm).trans (Nat.card_fin _)).symm.trans hr
  have size (k : Fin 9) (hk : r.moduleRank = heckeRank (fixedList k)) :
      Fintype.card (SimpleClass M.partner.carrier) = dualRank (fixedList k) := by
    rw [← Nat.card_eq_fintype_card,(h.partner M).rank,h.partner_label H M k (hr.trans hk)]
  cases r with
  | r2 =>
    obtain ⟨e,_,d⟩ := (h.partner M).exceptional_dims
      (h.partner_label H M 0 (hr.trans (rank_table 0).1.symm))
    exact ⟨e,d⟩
  | r4 => exact h.partner_four H M hr
  | r8 =>
    obtain ⟨e,_,d,_⟩ := (h.partner M).eight_columns
      (h.partner_label H M 3 (hr.trans (rank_table 3).1.symm))
    exact ⟨e,d⟩
  | r10 =>
    have t : s = .r10 :=
      (show ∀ m : Model, m.rank = 10 → m = .r10 by intro m; cases m <;> decide) s n
    subst s
    obtain ⟨F,nn,g,d⟩ := H.evaluation lift
    exact RankTen.realizes F nn g d
  | r12 =>
    have t : s = .r12 :=
      (show ∀ m : Model, m.rank = 12 → m = .r12 by intro m; cases m <;> decide) s n
    subst s
    obtain ⟨F,nn,g,d⟩ := H.evaluation lift
    exact RankTwelve.realizes ((size 5 (rank_table 5).1.symm).trans (rank_table 5).2.1)
      F nn g d
  | r16 =>
    have t : s = .r16 ∨ s = .r16' :=
      (show ∀ m : Model, m.rank = 16 → m = .r16 ∨ m = .r16' by
        intro m; cases m <;> decide) s n
    have card := (size 6 (rank_table 6).1.symm).trans (rank_table 6).2.1
    rcases t with rfl|rfl
    · obtain ⟨F,_,g,d⟩ := H.evaluation lift
      exact RankSixteen.realizes card F (g.trans RankSixteen.gram_eq) d
    · obtain ⟨F,_,g,d⟩ := H.evaluation lift
      exact RankSixteen.realizes card F (g.trans RankSixteen.gram_eq') d
  | r24 =>
    obtain ⟨e,_,d⟩ := (h.partner M).regular_dims
      (h.partner_label H M 8 (hr.trans (rank_table 8).1.symm))
    exact ⟨e,d⟩

end CatLib.MoritaClassification.HeckeCenter

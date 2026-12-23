/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 02:20:17 +08:00
-/
module

public import CatLib.FusionCategory.Composition.Step

/-! # Finite group composition series as successive simple quotients -/

@[expose] public section
noncomputable section
namespace CatLib.FusionSeries
open scoped Classical
universe u

/-- An epimorphism with simple target records a normal step and identifies
the corresponding quotient. The next step takes place in its kernel. -/
inductive GroupSeries : ∀ (G : Type u) [Group G], List Factor.{u} → Prop where
  | trivial {G : Type u} [Group G] [Subsingleton G] : GroupSeries G []
  | step {G Q : Type u} [Group G] [Group Q] [Fintype Q] [IsSimpleGroup Q]
      (f : G →* Q) (hf : Function.Surjective f) {s} (tail : GroupSeries f.ker s) :
      GroupSeries G (factor Q :: s)

variable {G : Type u} [Group G] [Finite G]

open Subgroup in
theorem simple_quotient [Nontrivial G] :
    ∃ (Q : Type u) (_ : Group Q) (_ : Fintype Q) (_ : IsSimpleGroup Q)
      (f : G →* Q), Function.Surjective f := by
  induction hn : Nat.card G using Nat.strong_induction_on generalizing G with
  | h n ih =>
    by_cases ex : ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ N ≠ ⊤
    · obtain ⟨N,hN,nb,nt⟩ := ex
      have lt : Nat.card (G ⧸ N) < n := by
        rw [← hn, ← N.index_eq_card, ← N.index_mul_card]
        exact lt_mul_of_one_lt_right (Nat.pos_of_ne_zero index_ne_zero_of_finite)
          (Finite.one_lt_card_iff_nontrivial.mpr ((N.nontrivial_iff_ne_bot).mpr nb))
      let : Nontrivial (G ⧸ N) := Finite.one_lt_card_iff_nontrivial.mp
        (by rw [← N.index_eq_card]; exact one_lt_index_of_ne_top nt)
      obtain ⟨Q,g,t,s,f,hf⟩ := ih _ lt (G := G ⧸ N) rfl
      exact ⟨Q,g,t,s,f.comp (QuotientGroup.mk' N),hf.comp (QuotientGroup.mk'_surjective N)⟩
    · let simple : IsSimpleGroup G := ⟨fun S h => by
        by_contra! bad
        exact ex ⟨S,h,bad.1,bad.2⟩⟩
      exact ⟨G,inferInstance,Fintype.ofFinite G,simple,MonoidHom.id G,Function.surjective_id⟩

theorem group_series (G : Type u) [Group G] [Finite G] : ∃ s, GroupSeries G s := by
  induction hn : Nat.card G using Nat.strong_induction_on generalizing G with
  | h n ih =>
    cases subsingleton_or_nontrivial G with
    | inl h => exact ⟨[],.trivial⟩
    | inr h =>
      obtain ⟨Q,g,t,s,f,hf⟩ := simple_quotient (G := G)
      have lt : Nat.card f.ker < n := by
        rw [← hn,← Subgroup.card_ker_mul_card_of_surjective hf]
        exact lt_mul_of_one_lt_right Nat.card_pos (Finite.one_lt_card_iff_nontrivial.mpr inferInstance)
      obtain ⟨l,p⟩ := ih _ lt (G := f.ker) rfl
      exact ⟨_,.step f hf p⟩

end CatLib.FusionSeries

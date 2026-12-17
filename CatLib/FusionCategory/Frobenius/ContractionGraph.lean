/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 05:45:05 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ContractionStep

/-! # From integral closed diagrams to arbitrary contraction graphs

Every edge has a unique output owner and input owner. This suffices
for the induction, even for disconnected graphs, self-loops, parallel
edges and empty color spaces. The open factors start with the powers
of δ dictated by their output arities.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Contraction
open Function
open scoped NNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

variable {E V : Type} [DecidableEq E] [DecidableEq V]
    {t : Finset V} {s : Finset E} {O I : V → Finset E} {u v : V} {e : E}
variable {D : E → Type} [∀ e, Fintype (D e)] {k : Type} [Field k]
    {A : Atoms D k} {δ : k} {w : AbsoluteValue k ℝ≥0} {F : V → Table D k}

variable [Fintype E] [IsAlgClosed k] [CharZero k]
    (hc : Closed A δ w) (hw : IsNonarchimedean w) (hd : δ ≠ 0) (hd' : w δ ≤ 1)
include hc hw hd hd'

theorem sum_le (ho : Own t s O) (hi : Own t s I)
    (hs : ∀ a ∈ t, Scaled A δ w (O a) (I a) (F a)) (x : Labels D) :
    w (∑ y ∈ slice s x, ∏ a ∈ t, F a y y) ≤ 1 := by
  induction s using Finset.strongInductionOn generalizing t O I F with
  | _ s ih =>
    by_cases h : s.Nonempty
    · obtain ⟨e,he,u,hu,v,hv,h₁,h₂,h₃⟩ := select_edge ho hi h
      rw [eliminate_sum ho hi (fun a ha => (hs a ha).supported) hu hv h₁ h₂]
      exact ih _ (Finset.erase_ssubset he)
        (ho.merge hu hv (.inl h₁)) (hi.merge hu hv (.inr h₂))
        (eliminate_scaled ho hi hc hw hd hd' hs hu hv h₁ h₂ h₃ x)
    · have he := Finset.not_nonempty_iff_eq_empty.mp h
      subst s
      rw [slice_empty,Finset.sum_singleton,map_prod]
      refine Finset.prod_le_one ?_
      intro a ha
      have hf := hs a ha
      rw [Finset.subset_empty.mp (ho.sub a ha), Finset.subset_empty.mp (hi.sub a ha)] at hf
      exact hf.closed hc x x

theorem graph_le (ho : Own t Finset.univ O) (hi : Own t Finset.univ I)
    (hs : ∀ a ∈ t, Scaled A δ w (O a) (I a) (F a)) :
    w (∑ y : Labels D, ∏ a ∈ t, F a y y) ≤ 1 := by
  cases isEmpty_or_nonempty (Labels D) with
  | inl _ => simp
  | inr h =>
    obtain ⟨x⟩ := h
    simpa only [slice_univ] using sum_le hc hw hd hd' ho hi hs x

end CatLib.Frobenius.Contraction

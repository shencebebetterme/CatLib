/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:10:02 +08:00
-/
module

public import CatLib.RepresentationTheory.OrientedBrauer.TraceWeights

/-! # The dimension on the tensor unit

For a general linear row the normalizing factor is n factorial.
For an orthogonal or symplectic row it is the product of the
first n odd positive integers.
-/

@[expose] public section
noncomputable section
namespace CatLib.OrientedBrauer
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false

theorem card_balanced (d : Bool → Bool) (n : ℕ) :
    Nat.card (Matching d (balanced d n)) = matchingCount d n := by
  let w : Weight ℚ d [] := fun _ _ => 1
  have h : Weight.Stable w := fun _ => rfl
  have count (l : List Bool) : Weight.total w l = (Nat.card (Matching d l) : ℚ) := by
    simp [Weight.total,w,Nat.card_eq_fintype_card]
  have u : Unique (Matching d []) := ⟨⟨.nil⟩,by intro a; cases a; rfl⟩
  apply Nat.cast_injective (R := ℚ)
  rw [← count]
  induction n with
  | zero =>
    cases e : d true <;> simp [balanced,matchingCount,e,Weight.mixed,pairCount,count]
  | succ n ih =>
    cases e : d true with
    | true =>
      simp only [balanced,matchingCount,e,ite_true] at ih ⊢
      rw [show 2*(n+1) = 2*n+2 by omega, Weight.total_mono w h e, Pick.sum_nil, add_zero,
        ih,pairCount,Nat.cast_mul]
    | false =>
      simp only [balanced,matchingCount,e,Bool.false_eq_true,ite_false] at ih ⊢
      rw [Weight.total_mixed w h e, Pick.sum_nil, add_zero, ih, Nat.factorial_succ,Nat.cast_mul]

variable {k : Type} [Field k] {t : k} {σ : Option k}

theorem finrank_probe (t : k) (s : Standard σ) (n : ℕ) :
    Module.finrank k (probe t σ n ⟶ 𝟙_ (Word t σ)) = matchingCount (dualColor σ) n := by
  rw [(testEquiv (balanced (dualColor σ) n) (𝟙_ (Word t σ))).finrank_eq]
  change Module.finrank k (𝟙_ (Word t σ) ⟶ word t σ (balanced (dualColor σ) n ++ [])) = _
  rw [List.append_nil, Module.finrank_eq_nat_card_basis (cupBasis t s (canonical_balanced σ n)),
    card_balanced]

theorem probe_zero (t : k) (σ : Option k) :
    probe t σ 0 = 𝟙_ (Word t σ) := by cases σ <;> rfl

theorem finrank_unit (t : k) (s : Standard σ) :
    Module.finrank k (𝟙_ (Word t σ) ⟶ 𝟙_ (Word t σ)) = 1 := by
  have h := finrank_probe t s 0
  rw [probe_zero] at h
  exact h.trans (by cases σ <;> rfl)

end CatLib.OrientedBrauer

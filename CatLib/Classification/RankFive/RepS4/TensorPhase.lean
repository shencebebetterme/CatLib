/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:10:51 +08:00
-/
module

public import CatLib.Classification.RankFive.RepS4.TensorParameters
public import CatLib.FusionCategory.FSymbol.Five.BinaryPhase

/-! # A complete invariant of S₄ associators

Twice the coefficient with six identical triplet labels is a sign.
It is unchanged by vertex rescaling and by exchanging the two triplets.
Matching this sign permits a tensor equivalence with every label fixed.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.RepS4
open FSymbol FSymbol.Five
set_option maxHeartbeats 1000000

theorem triplet_permutation (p : Equiv.Perm Label)
    (h : ∀ a b c, allows (table .repS4) a b c ↔ allows (table .repS4) (p a) (p b) (p c)) :
    p 3 = 3 ∨ p 3 = 4 := by
  let S (i : Label) := {j : Label // allows (table .repS4) i i j}
  let e : S 3 ≃ S (p 3) := p.subtypeEquiv (h 3 3)
  have T : ∀ i, Fintype.card (S 3) = Fintype.card (S i) → i = 3 ∨ i = 4 := by
    unfold S
    decide +kernel
  exact T _ (Fintype.card_congr e)

theorem triplet_eq (P : Data) : P.F 4 4 4 4 4 4 = P.F 3 3 3 3 3 3 := by
  obtain ⟨g,u,p⟩ := fixed_gauge P
  rw [← gauge_cube g P.F 4 4, ← gauge_cube g P.F 3 3]
  exact p.diagonal_eq

/-- The two roots are real. Complex conjugation fixes each tensor class. -/
def binary : BinaryPhase (table_laws .repS4) 1 where
  free := by decide +kernel
  phase F := 2 * F 3 3 3 3 3 3
  square P := by
    obtain ⟨g,u,p⟩ := fixed_gauge P
    rw [← gauge_cube g P.F 3 3]
    change (2 * (P.rescale g u).val 333333) ^ 2 = 1
    rw [mul_pow,p.diagonal_sq]
    norm_num
  gauge_iff P Q := by
    constructor
    · intro e
      obtain ⟨g,u,p⟩ := fixed_gauge P
      obtain ⟨j,v,q⟩ := fixed_gauge Q
      refine ⟨g,j,u,v,p.complete q ?_⟩
      change gauge g P.F 3 3 3 3 3 3 = gauge j Q.F 3 3 3 3 3 3
      rw [gauge_cube,gauge_cube]
      exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) e
    · rintro ⟨g,j,_,_,e⟩
      rw [← gauge_cube g P.F 3 3,e,gauge_cube]
  relabel P Q p g m r := by
    rw [r,gauge_cube]
    rcases triplet_permutation p m with h|h
    · rw [h]
    · rw [h,triplet_eq]
  map F σ := by rw [map_mul,map_ofNat]

end CatLib.RankFive.RepS4

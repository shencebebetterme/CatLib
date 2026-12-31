/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 15:40:24 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ChartIndicators
public import CatLib.FusionCategory.Frobenius.SeparateComponents

/-! # Lifting a component indicator to arbitrary precision -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Mixed

open IsLocalRing
variable {N G : Type} [Field N] [Group G] {ρ : G →* RingAut N}
    {W : ValuationSubring N} {D S : Subring N} {x r : N}

/-- Powers of each element of the maximal ideal approach zero. -/
def Cofinal (W : ValuationSubring N) : Prop :=
  ∀ x : N, W.valuation x < 1 → ∀ r : N, r ≠ 0 → ∃ n : ℕ, W.valuation x ^ n < W.valuation r

theorem pow_sub_one (w : W.valuation x ≤ 1) (n : ℕ) :
    W.valuation (x^n - 1) ≤ W.valuation (x-1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := W.valuation.map_add (x*(x^n-1)) (x-1)
    rw [map_mul,show x*(x^n-1)+(x-1) = x^(n+1)-1 by rw [pow_succ']; ring] at h
    exact h.trans (max_le ((mul_le_of_le_one_left zero_le w).trans ih) le_rfl)

/-- A valuation estimate for the idempotent lift used in Stacks Tag 05BU.
The polynomial is the one used in AxiomMath/Stacks,
[IntegerPolynomial.lean](https://github.com/AxiomMath/Stacks/blob/d759079eeb1f37f8ae49e7c725b6b6838ac64a9e/StacksFrontier/RingTheory/Idempotents/IntegerPolynomial.lean).
Here the target need only be zero or one in the residue field. -/
theorem improve (b : r = 0 ∨ r = 1) (s : W.valuation (x-r) < 1) (n : ℕ) :
    W.valuation (1 - (1 - x^n)^n - r) ≤ W.valuation (x-r)^n := by
  rcases b with rfl | rfl
  · rw [sub_zero] at s
    have v := pow_le_one₀ zero_le s.le (n := n)
    rw [← map_pow] at v
    have e := (W.valuation.map_sub 1 (x^n)).trans (max_le (map_one _).le v)
    have a := pow_sub_one e n
    rw [sub_zero,sub_zero,Valuation.map_sub_swap]
    rw [sub_right_comm,sub_self,zero_sub,Valuation.map_neg,map_pow] at a
    exact a
  have l := W.valuation.map_add (x-1) 1
  rw [sub_add_cancel,map_one,max_eq_right s.le] at l
  rw [sub_right_comm,sub_self,zero_sub,Valuation.map_neg,map_pow,Valuation.map_sub_swap _ 1]
  exact pow_le_pow_left₀ zero_le (pow_sub_one l n) _

variable {u : G → N}

theorem Near.lift [Finite G] (v : Binary u) (c : Cofinal W) (e : Near ρ W u x 1)
    (m : x ∈ S) (r : N) (n : r ≠ 0) : ∃ y ∈ S, Near ρ W u y r := by
  let _ := Fintype.ofFinite G
  obtain ⟨g,_,l⟩ := Finset.univ.exists_max_image (fun g => W.valuation (ρ g x - u g))
    Finset.univ_nonempty
  have w (g) : W.valuation (ρ g x - u g) < 1 := by simpa using e g
  obtain ⟨d,h⟩ := c _ (w g) r n
  refine ⟨_,S.sub_mem S.one_mem (S.pow_mem (S.sub_mem S.one_mem (S.pow_mem m d)) d),fun j => ?_⟩
  rw [map_sub (ρ j),map_one,map_pow,map_sub (ρ j),map_one,map_pow]
  exact ((improve (v j) (w j) d).trans
    (pow_le_pow_left₀ zero_le (l j (Finset.mem_univ _)) _)).trans_lt h

end Mixed

end CatLib.Frobenius.External.Companion.Specialization

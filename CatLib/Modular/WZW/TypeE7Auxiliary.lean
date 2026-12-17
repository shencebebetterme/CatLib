/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:43:26 +08:00
-/
module

public import CatLib.Modular.WZW.TypeE7Layer
public import CatLib.Modular.WZW.TypeE7Endpoints

/-! # Solving a neighboring E₇ row ahead of the induction order -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeE7
open DynkinType CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
attribute [local instance] Abelian.hasFiniteBiproducts
variable {k : ℕ} (hk : 1 ≤ k)
local notation "V" => vector hk
local notation "L" => Weight E₇ k
local notation "W" => Weight E₇ (k+1)
local notation "N" => 2 * E₇.shiftedLevel k

/-- The horizontal edges in both directions can be kept in the
sign argument if their dimensions are known and the negative phases
miss the arc. Only level-decreasing steps need reversal. -/
theorem solved_auxiliary (a : L) (l : Layer hk (E₇.level a.val))
    (da : Accurate a) (j : Fin 28) (small : a.val 6 < 5)
    (up : ∀ (x : W) (i : Fin 28), x.degree = a.degree + eps i →
      i ≠ 0 → i ≠ j → position a.val i < position a.val j ∧
        (i.val < 12 → Known hk x))
    (hor : ∀ (c : L) (i : Fin 28), c.degree = a.degree + eps i →
      E₇.level c.val = E₇.level a.val → Accurate c)
    (down : ∀ (c : L) (i : Fin 28), a.degree = c.degree + eps i →
      E₇.level c.val = E₇.level a.val → Accurate c ∧
        (gap a j).toNat < position a.val 0 + position a.val i ∧
        position a.val 0 + position a.val i < (N : ℕ)) : Solved hk a := by
  intro m f e x
  refine arc_row hk a j (gap_lt a small j) f e ?_ x
  intro w hw
  obtain ⟨⟨s,i⟩,he⟩ := vector_difference_support hk a f e w hw
  cases s with
  | false =>
    obtain ⟨c,rfl,le,_,hc⟩ := negative_interior a w i he
    rcases le.eq_or_lt with eq|lt
    · obtain ⟨dc,lo,hi⟩ := down c i hc eq
      exact Or.inr ⟨outside_down a c j i hc lo hi,
        edge_nonpos hk a f e da _ (known_interior hk c dc) (false,i) he⟩
    exact (hw (reverse_zero hk a f e c (l c lt).2 (false,i) he)).elim
  | true =>
    change w.degree = a.degree + eps i at he
    by_cases hi : i = 0
    · exact Or.inl (Or.inl (hi ▸ he))
    by_cases hi' : i = j
    · exact Or.inl (Or.inr (Or.inl (hi' ▸ he)))
    obtain ⟨lt,kn⟩ := up w i he hi hi'
    have h := gap_nonneg a j
    have lo : (gap a j).toNat < gap a i := by unfold gap at h ⊢; omega
    refine Or.inr ⟨outside_up a j w i he lo (gap_lt a small i),
      edge_nonpos hk a f e da _ ?_ (true,i) he⟩
    by_cases hr : i.val < 12
    · exact kn hr
    have eq := level_eq_add a w i he
    rw [ite_eq_right hr,add_zero] at eq
    let c : L := ⟨w.val,eq.le.trans a.property⟩
    exact known_interior hk c (hor c i he eq)

theorem up_coordinate {l : ℕ} (a : L) (x : Weight E₇ l) (i : Fin 28)
    (he : x.degree = a.degree + eps i) (j : Fin 7) (hj : a.val j = 0) : 0 ≤ eps i j := by
  have e : (x.val j : ℤ) = (a.val j : ℤ) + eps i j := congrFun he j
  omega

theorem down_coordinate (a c : L) (i : Fin 28) (he : a.degree = c.degree + eps i)
    (j : Fin 7) (hj : a.val j = 0) : eps i j ≤ 0 := by
  have e : (a.val j : ℤ) = (c.val j : ℤ) + eps i j := congrFun he j
  omega

theorem down_index (a c : L) (i : Fin 28) (he : a.degree = c.degree + eps i)
    (hl : E₇.level c.val = E₇.level a.val) : 12 ≤ i.val := by
  have := level_eq_add c a i he
  split at this <;> omega

end CatLib.WZW.TypeE7

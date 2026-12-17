/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 02:00:36 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.StrictFamily

/-! # Two extra vectors from a relation among local primitives

At a nonzero coefficient y of a relation, take two twists yx, yz
that move the y primitive. The two resulting differences are invisible
to the outer tests at y and z, and the first also at x. They are independent modulo
the retained primitives, as the two twists annihilate one another's
differences and have semisimple zero eigenvalue.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Boundary
open Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {α E κ : Type} [AddCommGroup E] [Module ℂ E]
    {v : α → E} {F : α → α → End ℂ E}
    (support : ∀ i j k, k ≠ i → k ≠ j → F i j (v k) = 0)
    (laws : PairLaws F)

include support laws in
theorem kill_two [Fintype α] {c : α → ℂ} (rel : ∑ i, c i • v i = 0)
    {y : α} (hy : c y ≠ 0) {x z : α} (ne : x ≠ z) :
    F y x (F y z (v y)) = 0 := by
  have a : (F y x * F y z) (∑ i, c i • v i) = 0 := by rw [rel,map_zero]
  rw [map_sum,Finset.sum_eq_single y,map_smul] at a
  · exact (smul_eq_zero.mp a).resolve_left hy
  · intro i _ h
    rw [map_smul]
    by_cases b : i = z
    · rw [(laws.touch _ _ _).eq,End.mul_apply,support _ _ _ h (b ▸ ne.symm),map_zero,smul_zero]
    rw [End.mul_apply,support _ _ _ h b,map_zero,smul_zero]
  simp

variable [Fintype κ] [FiniteDimensional ℂ E]

include support laws in
theorem chain_rank [Fintype α] (t : κ → α) (inj : Function.Injective t)
    (a : κ → α) (off : ∀ i, a i ∉ Set.range t)
    (hit : ∀ i, F (t i) (a i) (v (t i)) ≠ 0)
    (x y z : κ) (ne : x ≠ z)
    (left : F (t y) (t x) (v (t y)) ≠ 0)
    (right : F (t y) (t z) (v (t y)) ≠ 0)
    (sep₂ : Commute (F (t z) (a z)) (F (t y) (t x)))
    (c : α → ℂ) (rel : ∑ i, c i • v i = 0) (hy : c (t y) ≠ 0) :
    Fintype.card κ + 2 ≤ finrank ℂ E := by
  let D (i : κ) := F (t y) (t i)
  let w (i : κ) := D i (v (t y))
  let A (i : κ) := F (t i) (a i)
  have out (i j : κ) : t j ≠ a i := fun e => off i ⟨j,e⟩
  have coord (i : κ) (b : κ → ℂ) :
      A i (∑ k, b k • v (t k)) = b i • A i (v (t i)) := by
    rw [map_sum,Finset.sum_eq_single i,map_smul]
    · intro j _ h
      rw [map_smul,show A i (v (t j)) = 0 from support _ _ _ (inj.ne h) (out i j),smul_zero]
    simp
  have vanish (i j : κ) (comm : Commute (A i) (D j)) : A i (w j) = 0 := by
    by_cases e : i = y
    · subst i
      exact kill_two support laws rel hy (out y j).symm
    rw [show w j = D j (v (t y)) from rfl,← End.mul_apply,comm.eq,End.mul_apply,
      show A i (v (t y)) = 0 from support _ _ _ (inj.ne (Ne.symm e)) (out _ _),map_zero]
  have touch (i) : Commute (A i) (D i) := by
    unfold D; rw [laws.symm]; exact laws.touch _ _ _
  let u : κ ⊕ Bool → E := Sum.elim (v ∘ t) (fun b => if b then w x else w z)
  suffices LinearIndependent ℂ u by
    simpa only [Fintype.card_sum,Fintype.card_bool] using this.fintype_card_le_finrank
  rw [Fintype.linearIndependent_iff]
  intro b hb
  rw [Fintype.sum_sum_type,Fintype.sum_bool] at hb
  let d (i) := b (Sum.inl i)
  let s := b (Sum.inr true)
  let r := b (Sum.inr false)
  change ∑ i, d i • v (t i) + (s • w x + r • w z) = 0 at hb
  have zero (i : κ) (l : Commute (A i) (D x)) (h : Commute (A i) (D z)) : d i = 0 := by
    have e := congrArg (A i) hb
    rw [map_add,coord,map_add,map_smul,map_smul,vanish i x l,vanish i z h,smul_zero,
      smul_zero,add_zero,add_zero,map_zero] at e
    exact (smul_eq_zero.mp e).resolve_right (hit i)
  have dy := zero y (laws.touch _ _ _) (laws.touch _ _ _)
  have dz := zero z sep₂ (touch z)
  have clear (j) (hj : d j = 0) : D j (∑ i, d i • v (t i)) = 0 := by
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hy' : i = y
    · rw [hy',dy,zero_smul,map_zero]
    by_cases hj' : i = j
    · rw [hj',hj,zero_smul,map_zero]
    rw [map_smul,show D j (v (t i)) = 0 from support _ _ _ (inj.ne hy') (inj.ne hj'),smul_zero]
  have hr : r = 0 := by
    have e := congrArg (D z) hb
    rw [map_add,clear z dz,map_add,map_smul,map_smul,
      show D z (w x) = 0 from kill_two support laws rel hy (inj.ne ne.symm),
      smul_zero,zero_add,zero_add,map_zero] at e
    exact (smul_eq_zero.mp e).resolve_right fun h => right (laws.square _ _ _ h)
  rw [hr,zero_smul,add_zero] at hb
  have dx : d x = 0 := by
    have e := congrArg (A x) hb
    rw [map_add,coord,map_smul,vanish x x (touch x),smul_zero,add_zero,map_zero] at e
    exact (smul_eq_zero.mp e).resolve_right (hit x)
  have hs : s = 0 := by
    have e := congrArg (D x) hb
    rw [map_add,clear x dx,map_smul,zero_add,map_zero] at e
    exact (smul_eq_zero.mp e).resolve_right fun h => left (laws.square _ _ _ h)
  rw [hs,zero_smul,add_zero] at hb
  rintro (i|(_|_))
  · have e := coord i d
    rw [hb,map_zero] at e
    exact (smul_eq_zero.mp e.symm).resolve_right (hit i)
  · exact hr
  · exact hs

end CatLib.Frobenius.Boundary

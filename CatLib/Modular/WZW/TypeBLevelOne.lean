/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:54:27 +08:00
-/
module

public import CatLib.Modular.WZW.TypeBWallColumns
public import CatLib.Modular.WZW.TypeBRotation
public import CatLib.Modular.WZW.AdditiveGenerators

/-! # First-wall vanishing at level one in type B

A nonzero dimension would force the vector character to be its vacuum
value times the central sign. Removing a vector from the highest weight
reduces this to a test on one coordinate. If there is no vector to remove,
the weight is one of the integral columns.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeB
open DynkinType Finset
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
variable {n : ℕ} (hn : 2 ≤ n)
local notation "T" => B n hn
local notation "U" => spinNode hn

private theorem first_position_one (b : Weight (T) 1) (hb : (T).level b.val = 1)
    (p : Fin n) (hp : p.val = 0) : ((T).shiftedLevel 1 : ℤ) ≤ position hn b.val p := by
  let q : Fin n := ⟨1,by omega⟩
  have e := doubled_first hn (fun i => (b.val i : ℤ)+1) p q hp rfl
  have h : (T).signedLevel (fun i => (b.val i : ℤ)+1) =
      (↑((T).level b.val + ∑ i, (T).comark i) : ℤ) := by
    simp [signedLevel, level, mul_add, sum_add_distrib, mul_comm]
  rw [h,hb] at e
  have g := position_step hn b.val p q (by dsimp [q]; omega)
  unfold position at *
  rw [shiftedLevel,dualCoxeter]
  omega

private theorem after_vector (a : Weight (T) 2) (ha : (T).level a.val = 2)
    (p : Fin n) (hp : p.val = 0) (hx : a.val p ≠ 0) :
    1 + ∑ j, y hn 1 a.val j ≠ (1 + ∑ j, y hn 1 0 j) * (-1 : ℂ) ^ a.val (U) := by
  let u : Fin n → ℕ := a.val - Pi.single p 1
  have he : Pi.single p 1 + u = a.val := by
    ext i
    by_cases h : i = p
    · subst i
      simp [u]
      omega
    simp [u,h]
  have hu : (T).level u = 1 := by
    rw [← he,level_add,level_single,show (T).comark p = 1 by simp [comark,hp]] at ha
    omega
  let b : Weight (T) 1 := ⟨u,hu.le⟩
  have d : a.degree = b.degree + step (true,p) := by
    rw [← vector_degree hn le_rfl p hp]
    ext i
    change (a.val i : ℤ) = (u i : ℤ) + ((Pi.single (⟨0,by omega⟩ : Fin n) 1 : Fin n → ℕ) i : ℤ)
    rw [show (⟨0,by omega⟩ : Fin n) = p by exact Fin.ext hp.symm, ← he, Pi.add_apply,
      Nat.cast_add,add_comm]
  have s (i : Fin n) (hi : i.val ≠ 0) : a.val i = b.val i := by
    have hne : i ≠ p := fun e => hi ((congrArg Fin.val e).trans hp)
    change _ = u i
    rw [← he,Pi.add_apply,Pi.single_eq_of_ne hne,zero_add]
  rw [s (U) (by have := spinNode_last hn; omega),← interior_one_sum hn b]
  intro hh
  have h := add_left_cancel hh
  rw [← sub_eq_zero, ← sum_sub_distrib, sum_eq_single_of_mem p (mem_univ _)
    (fun j _ hj => sub_eq_zero.mpr (y_shift_other hn 1 b.val a.val (true,p) d j hj)),
    sub_eq_zero] at h
  have e := (y_shift_eq_iff hn 1 b a.val (true,p) d).mp h
  have := first_position_one hn b hu p hp
  simp only [ite_true] at e
  omega

theorem firstWall : (T).FirstWallVanishing 1 le_rfl := by
  apply firstWall_one hn
  intro a ha
  let p : Fin n := ⟨0,by omega⟩
  by_cases h : a.val p = 0
  · have e := first_eq_level hn a p rfl h
    rw [ha, Nat.cast_ofNat] at e
    have bound (m : ℤ) : m ≤ 2 * (m.toNat : ℤ) := by omega
    obtain ⟨r,hr,_,rfl⟩ := region_exterior hn (k := 2) le_rfl (boxes n a.degree).toNat a
      ⟨e.le,by rw [e]; decide,bound _⟩
    have h₂ : 2 ≤ r := by
      by_contra! hl
      rcases (show r = 0 ∨ r = 1 by omega) with rfl|rfl
      · rw [first_exterior hn le_rfl _ hr,ite_eq_left rfl] at e
        omega
      · simp [exterior,exteriorLabel,rank,p,show 1 ≠ n by omega] at h
    rw [column_even hn r,mul_one]
    exact fun g => sum_column_ne hn r h₂ hr (add_left_cancel g)
  exact after_vector hn a ha p rfl h

end CatLib.WZW.TypeB

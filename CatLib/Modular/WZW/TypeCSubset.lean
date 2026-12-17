/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:22:33 +08:00
-/
module

public import CatLib.Modular.WZW.TypeCTriangular
public import CatLib.Modular.WZW.TypeCElementary

/-! # Dominant representatives of signed subsets in type C

A dominant sum of distinct signed letters has level at most one and
at most as many boxes as letters. Consequently its highest label is
an exterior label of order at most the subset cardinality.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeC
open Finset DynkinType
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k)
local notation "T" => C n hn
local notation "J" => Bool × Fin n
local notation "E" => exterior hn hk

/-- The number of boxes of a dominant weight, extended additively. -/
def boxes (n : ℕ) : (Fin n → ℤ) →+ ℤ where
  toFun a := ∑ i, ((i.val+1 : ℕ) : ℤ) * a i
  map_zero' := by simp
  map_add' a b := by simp [mul_add, sum_add_distrib]

theorem boxes_exterior (r : ℕ) (hr : r ≤ n) :
    boxes n ((E) r).degree = (r : ℤ) := by
  cases r with
  | zero => simp [boxes, exterior, Weight.degree, exteriorLabel]
  | succ r =>
    let j : Fin n := ⟨r,hr⟩
    have he : ((E) (r+1)).degree = Pi.single j 1 := by
      ext i
      simp [exterior,Weight.degree,exteriorLabel,Pi.single_apply,j,Fin.ext_iff]
    rw [he]
    simp [boxes, Pi.single_apply,j]

include hn in
theorem boxes_eps (i : Fin n) : boxes n (eps i) = 1 := by
  have e := congrArg (boxes n) (exterior_succ_degree hn (k := 1) le_rfl i.val i.isLt)
  rw [map_add, boxes_exterior hn le_rfl _ i.isLt, boxes_exterior hn le_rfl _ i.isLt.le,
    Nat.cast_succ] at e
  exact (add_left_cancel e).symm

theorem level_eps (i : Fin n) :
    (T).signedLevel (eps i) = if i.val = 0 then 1 else 0 := by
  have e := congrArg (T).signedLevel (exterior_succ_degree hn (k := 1) le_rfl i.val i.isLt)
  have lv (r : ℕ) (hr : r ≤ n) :
      (T).signedLevel (exterior hn le_rfl r).degree = if r = 0 then 0 else 1 := by
    change (T).signedLevel (fun i => (exteriorLabel r i : ℤ)) = _
    rw [(T).signedLevel_cast]
    cases r with
    | zero => simp [level,exteriorLabel]
    | succ r =>
      let j : Fin n := ⟨r,hr⟩
      have he : (exteriorLabel (r+1) : Fin n → ℕ) = Pi.single j 1 := by
        ext i
        simp [exteriorLabel,Pi.single_apply,j,Fin.ext_iff]
      simp [level,he,comark,Pi.single_apply]
  rw [map_add,lv _ i.isLt, lv _ i.isLt.le] at e
  simp only [Nat.succ_ne_zero, ↓reduceIte] at e
  change (1 : ℤ) = (if i.val = 0 then 0 else 1) + (T).signedLevel (eps i) at e
  split_ifs at * <;> omega

theorem boxes_subset (s : Finset (J)) :
    boxes n ((T).dynkinCoordinates (subsetWeight hn s)) ≤ s.card := by
  rw [subsetWeight_coords, map_sum]
  calc
    _ ≤ ∑ _ ∈ s, (1 : ℤ) := by
      refine sum_le_sum fun j _ => ?_
      rcases j with ⟨_ | _,i⟩ <;> simp [step,boxes_eps hn]
    _ = _ := by simp

theorem level_subset (s : Finset (J)) :
    (T).signedLevel ((T).dynkinCoordinates (subsetWeight hn s)) ≤ 1 := by
  let z : Fin n := ⟨0,by omega⟩
  rw [subsetWeight_coords, map_sum]
  calc
    _ ≤ ∑ j ∈ s, if j = (true,z) then (1 : ℤ) else 0 := by
      refine sum_le_sum fun j _ => ?_
      rcases j with ⟨_ | _,i⟩ <;> simp [step,level_eps hn,z,Fin.ext_iff]
      split_ifs <;> omega
    _ ≤ 1 := by rw [sum_ite_eq']; split <;> omega

theorem dominant_subset (s : Finset (J))
    (h : ∀ i, 0 ≤ (T).dynkinCoordinates (subsetWeight hn s) i) :
    ∃ r : ℕ, r ≤ n ∧ r ≤ s.card ∧ subsetWeight hn s = ((E) r).vector := by
  let d := (T).dynkinCoordinates (subsetWeight hn s)
  let a := fun i => (d i).toNat
  have ha : (fun i => (a i : ℤ)) = d := funext fun i => Int.toNat_of_nonneg (h i)
  have le := level_subset hn s
  change (T).signedLevel d ≤ 1 at le
  rw [← ha,(T).signedLevel_cast] at le
  have hle : (T).level a ≤ 1 := by exact_mod_cast le
  let x : Weight (T) k := ⟨a,hle.trans hk⟩
  obtain ⟨r,hr,e⟩ := eq_exterior_of_level hn hk x hle
  have he : ((E) r).degree = d := e ▸ (show x.degree = d from ha)
  have hc := boxes_subset hn s
  change boxes n d ≤ s.card at hc
  rw [← he,boxes_exterior hn hk r hr] at hc
  refine ⟨r,hr,by exact_mod_cast hc,?_⟩
  change _ = (T).dynkinCoordinates.symm ((E) r).degree
  rw [he,show d = (T).dynkinCoordinates _ from rfl,Equiv.symm_apply_apply]

end CatLib.WZW.TypeC

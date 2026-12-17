/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:17:11 +08:00
-/
module

public import CatLib.Modular.WZW.TypeCLetter
public import CatLib.Modular.WZW.CharacterGrading

/-! # Unitriangularity on the type C fundamental labels

The dominant weights of level at most one are the exterior labels.
Adding one positive vector letter increases height strictly. Thus the
lower terms of an exterior character involve only earlier exterior labels.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeC
open DynkinType Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k)
local notation "T" => C n hn
local notation "E" => exterior hn hk
local notation "H" => fun r => DynkinType.height (T) (Weight.degree ((E) r))

theorem height_eps_pos (j : Fin n) : 0 < (T).height (eps j) := by
  have hp : 0 < (T).height ((T).cartan j) := by
    rw [(T).height_simple]
    have := (T).d_pos j
    positivity
  by_cases h : j.val + 1 = n
  · rw [← eps_last hn j h, map_add] at hp
    omega
  let l : Fin n := ⟨j.val+1,by omega⟩
  rw [← eps_step hn j l rfl, map_add]
  exact add_pos (height_eps_pos l) hp
termination_by n - j.val
decreasing_by omega

theorem exterior_succ_degree (r : ℕ) (hr : r < n) :
    ((E) (r+1)).degree = ((E) r).degree + eps ⟨r,hr⟩ := by
  ext i
  simp only [Weight.degree, exterior, exteriorLabel, eps, Pi.add_apply, Fin.ext_iff]
  split_ifs <;> omega

theorem exterior_height_lt {r s : ℕ} (hrs : r < s) (hs : s ≤ n) : (H) r < (H) s := by
  have step (i : ℕ) (hi : i < n) : (H) i < (H) (i+1) := by
    dsimp only
    rw [exterior_succ_degree hn hk i hi, map_add]
    exact lt_add_of_pos_right _ (height_eps_pos hn _)
  induction s,hrs using Nat.le_induction with
  | base => exact step r hs
  | succ j _ ih => exact (ih (by omega)).trans (step j hs)

theorem eq_exterior_of_level (a : Weight (T) k) (ha : (T).level a.val ≤ 1) :
    ∃ r : ℕ, r ≤ n ∧ a = (E) r := by
  by_cases h : ∀ i, a.val i = 0
  · refine ⟨0,Nat.zero_le _,Subtype.ext ?_⟩
    funext i
    simp [exterior,exteriorLabel,h]
  obtain ⟨i,hi⟩ := not_forall.mp h
  have hi' : a.val i ≤ 1 := ((T).coord_le_level a.val i).trans ha
  refine ⟨i.val+1,i.isLt,Subtype.ext ?_⟩
  funext j
  change a.val j = if j.val+1 = i.val+1 then 1 else 0
  by_cases hji : j = i
  · subst j
    rw [ite_eq_left rfl]
    omega
  rw [ite_eq_right (fun h => hji (Fin.ext (Nat.add_right_cancel h)))]
  have le : a.val j + a.val i ≤ (T).level a.val := by
    have s := sum_le_sum_of_subset_of_nonneg (f := a.val) (subset_univ ({j,i} : Finset (Fin n)))
      (fun _ _ _ => Nat.zero_le _)
    simpa [level, comark, hji] using s
  omega

/-- Only earlier exterior labels occur in the difference from the Weyl character. -/
private theorem exterior_triangular_aux (r : ℕ) (hr : r ≤ n) :
    ∀ b : Weight (T) k,
      ((E) r).actualCharacter b = (T).character k ((E) r).val b +
        ∑ i : Fin r, ((E) r).characterCoefficient ((E) i.val) *
          (T).character k ((E) i.val).val b := by
  intro b
  rw [Weight.actualCharacter_lower]
  congr 1
  symm
  apply sum_bij (fun i _ => (E) i.val)
  · intro i _
    refine mem_filter.mpr ⟨mem_univ _, exterior_height_lt hn hk i.isLt hr, ?_⟩
    apply le_trans (exterior_level hn i.val)
    have := i.isLt
    let j : Fin n := ⟨r-1,by omega⟩
    have hj : j.val + 1 = r := by dsimp [j]; omega
    have eq : ((E) r).val j = 1 := ite_eq_left hj
    exact eq ▸ (T).coord_le_level ((E) r).val j
  · intro i _ j _ he
    have eq : (H) i.val = (H) j.val := congrArg (fun x : Weight (T) k => (T).height x.degree) he
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with h | h | h
    · exact ((exterior_height_lt hn hk h (by omega)).ne eq).elim
    · exact h
    · exact ((exterior_height_lt hn hk h (by omega)).ne eq.symm).elim
  · intro a ha
    obtain ⟨_,h,h'⟩ := mem_filter.mp ha
    obtain ⟨s,hs,rfl⟩ := eq_exterior_of_level hn hk a (h'.trans (exterior_level hn r))
    have hsr : s < r := by
      rcases lt_trichotomy s r with e | e | e
      · exact e
      · subst s
        exact (lt_irrefl _ h).elim
      · exact ((exterior_height_lt hn hk e hs).not_ge h.le).elim
    exact ⟨⟨s,hsr⟩,mem_univ _,rfl⟩
  · intro i _
    rfl


/-- The root-lattice quotient in type C is detected by parity of the number of boxes. -/
def parity (n : ℕ) : (Fin n → ℤ) →+ ZMod 2 where
  toFun a := ∑ i, ((i.val+1 : ℕ) : ZMod 2) * (a i : ZMod 2)
  map_zero' := by simp
  map_add' a b := by simp [mul_add, sum_add_distrib]

theorem parity_exterior (r : ℕ) (hr : r ≤ n) :
    parity n ((E) r).degree = (r : ZMod 2) := by
  cases r with
  | zero => simp [parity, exterior, Weight.degree, exteriorLabel]
  | succ r =>
    let j : Fin n := ⟨r,hr⟩
    have he : ((E) (r+1)).degree = Pi.single j 1 := by
      ext i
      simp [exterior,Weight.degree,exteriorLabel,Pi.single_apply,j,Fin.ext_iff]
    rw [he]
    simp [parity, Pi.single_apply,j]

include hn hk in
theorem parity_eps (i : Fin n) : parity n (eps i) = 1 := by
  have e := congrArg (parity n) (exterior_succ_degree hn hk i.val i.isLt)
  rw [map_add, parity_exterior hn hk _ i.isLt, parity_exterior hn hk _ i.isLt.le,
    Nat.cast_succ] at e
  exact (add_left_cancel e).symm

include hn in
theorem parity_cartan (i : Fin n) : parity n ((T).cartan i) = 0 := by
  have ep := parity_eps hn (k := 1) le_rfl
  by_cases h : i.val+1 = n
  · rw [← eps_last hn i h, map_add, ep]
    decide
  let j : Fin n := ⟨i.val+1, by omega⟩
  have e := congrArg (parity n) (eps_step hn i j rfl)
  rwa [map_add, ep, ep, add_eq_left] at e

/-- The immediately preceding exterior label has opposite parity and
therefore cannot contribute to the lower terms. -/
theorem exterior_triangular (r : ℕ) (hr : r ≤ n) :
    ∃ c : Fin (r-1) → ℂ, ∀ b : Weight (T) k,
      ((E) r).actualCharacter b = (T).character k ((E) r).val b +
        ∑ i, c i * (T).character k ((E) i.val).val b := by
  refine ⟨fun i => ((E) r).characterCoefficient ((E) i.val), fun b => ?_⟩
  rw [exterior_triangular_aux hn hk r hr b]
  cases r with
  | zero => rfl
  | succ r =>
    have h : ((E) (r+1)).characterCoefficient ((E) r) = 0 := by
      apply Weight.characterCoefficient_grading (t := T) (parity n) (parity_cartan hn)
      rw [parity_exterior hn hk (r+1) hr, parity_exterior hn hk r (by omega)]
      simp
    rw [Fin.sum_univ_castSucc, Fin.val_last, h, zero_mul, add_zero]
    rfl

end CatLib.WZW.TypeC

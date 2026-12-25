/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 10:33:02 +08:00
-/
module

public import CatLib.Algebra.Cosimplicial.Parity

/-! # Alternating products and cancellation of double faces

The product takes values in any commutative group. Splitting the index
rectangle along the diagonal pairs two occurrences of each term.
-/

@[expose] public section
noncomputable section
namespace CatLib.Cosimplicial
open CategoryTheory SimplexCategory Simplicial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {R : Type*} [CommRing R]

variable {m : ℕ} {G : Type*} [Group G] {H : Type*} [CommGroup H]

/-- The multiplicative alternating sum. -/
def alternating (f : Fin (m+2) → H) : H := ∏ i, f i ^ ((-1 : ℤ) ^ i.val)

theorem alternating_eq (f : Fin (m+2) → H) :
    alternating f = ((evens m).map f).prod * ((odds m).map f).prod⁻¹ := by
  have he : (evens m).toFinset = {i ∈ (Finset.univ : Finset (Fin (m+2))) | Even i.val} := by
    ext i
    simp [mem_evens, Nat.even_iff]
  have ho : (odds m).toFinset = {i ∈ (Finset.univ : Finset (Fin (m+2))) | ¬Even i.val} := by
    ext i
    simp only [List.mem_toFinset, mem_odds, Finset.mem_filter_univ, Nat.even_iff]
    omega
  rw [← List.prod_toFinset f (nodup_evens _), ← List.prod_toFinset f (nodup_odds _), he, ho]
  unfold alternating
  have sign (i : Fin (m+2)) : f i ^ ((-1 : ℤ) ^ i.val) =
      if Even i.val then f i else (f i)⁻¹ := by
    rw [neg_one_pow_eq_ite]
    split <;> simp
  simp only [sign, Finset.prod_ite, Finset.prod_inv_distrib]

theorem map_alternating (f : G →* H) (s : Fin (m+2) → G) :
    f (((evens m).map s).prod * ((odds m).map s).prod⁻¹) =
      alternating (fun i => f (s i)) := by
  rw [alternating_eq, map_mul, map_inv, map_list_prod, map_list_prod, List.map_map, List.map_map]
  rfl

/-- Double alternation is trivial for every array satisfying the coface identity. -/
theorem alternating_alternating (f : Fin (m+2) → Fin (m+3) → H)
    (eq : ∀ i j : Fin (m+2), i ≤ j → f i j.succ = f j i.castSucc) :
    alternating (fun i => alternating (f i)) = 1 := by
  let s := {ij ∈ (Finset.univ : Finset (Fin (m+2) × Fin (m+3))) | ij.2.val ≤ ij.1.val}
  let flip (p : Fin (m+2) × Fin (m+3)) (e : p ∈ s) : Fin (m+2) × Fin (m+3) :=
    (p.2.castLT (lt_of_le_of_lt (show p.2.val ≤ p.1.val from (Finset.mem_filter.mp e).2) p.1.isLt), p.1.succ)
  simp only [alternating, ← Finset.prod_zpow, ← Finset.prod_product', Finset.univ_product_univ]
  rw [← Finset.prod_mul_prod_compl s, mul_eq_one_iff_eq_inv, ← Finset.prod_inv_distrib]
  apply Finset.prod_bij flip
  · intro p e
    simp [s, flip]
    exact Nat.lt_succ_of_le (Finset.mem_filter.mp e).2
  · intro p e q d h
    have a := congrArg (fun x => (x : Fin (m+2) × Fin (m+3)).1.val) h
    have b := congrArg (fun x => (x : Fin (m+2) × Fin (m+3)).2.val) h
    simp only [flip, Fin.val_castLT, Fin.val_succ] at a b
    exact Prod.ext (Fin.ext (Nat.succ.inj b)) (Fin.ext a)
  · rintro ⟨i,j⟩ h
    simp [s] at h
    have nj : j ≠ 0 := by rintro rfl; exact Nat.not_lt_zero _ h
    refine ⟨(j.pred nj,i.castSucc), ?_, ?_⟩
    · simp [s]
      omega
    · simp [flip]
  · rintro ⟨i,j⟩ h
    have le : j.val ≤ i.val := (Finset.mem_filter.mp h).2
    let k := j.castLT (le.trans_lt i.isLt)
    have e : f k i.succ = f i j := eq k i le
    change (f i j ^ ((-1 : ℤ) ^ j.val)) ^ ((-1 : ℤ) ^ i.val) =
      ((f k i.succ ^ ((-1 : ℤ) ^ i.succ.val)) ^ ((-1 : ℤ) ^ j.val))⁻¹
    rw [e, Fin.val_succ, pow_succ, mul_neg_one, zpow_neg, inv_zpow, inv_inv,
      ← zpow_mul, ← zpow_mul, mul_comm]

end CatLib.Cosimplicial

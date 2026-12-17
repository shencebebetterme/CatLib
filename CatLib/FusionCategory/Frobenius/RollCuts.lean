/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 07:51:20 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.BlockSuffix

/-! # Transporting a system of interval generators past a packet exchange -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk.Intervals
open ArtinBraid BraidPadding
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {G : Type*} [Group G] {s : ℕ → G} {N : ℕ}

def Covers (s : ℕ → G) (K : Subgroup G) (U : Finset ℕ) : Prop :=
  ∀ u ∈ U, ∀ v ∈ U, u ≤ v → twist s u (v-u) ∈ K

theorem covers_insert (K : Subgroup G) {U : Finset ℕ} {i n m : ℕ}
    (hi : i ∈ U) (hj : i+n+m ∈ U) (out : ∀ u ∈ U, u ≤ i ∨ i+n+m ≤ u) :
    Covers s K (insert (i+n) U) ↔ Covers s K U ∧
      twist s i n ∈ K ∧ twist s (i+n) m ∈ K ∧
      (∀ u ∈ U, u ≤ i → twist s u (i+n-u) ∈ K) ∧
      (∀ q ∈ U, i+n+m ≤ q → twist s (i+n) (q-(i+n)) ∈ K) := by
  constructor
  · intro e
    have h := Finset.mem_insert_self (i+n) U
    exact ⟨fun u a v b => e u (Finset.mem_insert_of_mem a) v (Finset.mem_insert_of_mem b),
      by simpa using e i (Finset.mem_insert_of_mem hi) _ h (by omega),
      by simpa using e _ h _ (Finset.mem_insert_of_mem hj) (by omega),
      fun u a b => e u (Finset.mem_insert_of_mem a) _ h (by omega),
      fun q a b => e _ h _ (Finset.mem_insert_of_mem a) (by omega)⟩
  rintro ⟨c,_,_,l,r⟩ u a v b uv
  by_cases z : u = v
  · simp [z,twist]
  rcases Finset.mem_insert.mp a with rfl|a <;> rcases Finset.mem_insert.mp b with rfl|b
  · contradiction
  · exact r _ b ((out _ b).resolve_left (by omega))
  · exact l _ a ((out _ a).resolve_right (by omega))
  · exact c _ a _ b uv

variable (H : Artin s N)
include H

theorem roll_fixed (i n m u v : ℕ) (h : i+n+m ≤ N) (hv : v ≤ N)
    (a : u ≤ i ∨ i+n+m ≤ u) (b : v ≤ i ∨ i+n+m ≤ v) :
    MulAut.conj (roll s i n m) (twist s u (v-u)) = twist s u (v-u) := by
  apply conj_fixed
  refine roll_commute _ _ _ fun k l r => ?_
  by_cases z : u ≥ v
  · rw [Nat.sub_eq_zero_of_le z,twist]; exact Commute.one_left _
  rcases a with a|a
  · rcases b with b|b
    · exact (restrict_twist H _ _ (by omega) _ fun t t₁ t₂ =>
        (H.far t k (by omega) (by omega)).symm).symm
    · exact twist_local H _ _ k (by omega) (a.trans l) (by omega)
  exact (restrict_twist H _ _ (by omega) _ fun t t₁ t₂ =>
    H.far k t (by omega) (by omega)).symm

theorem roll_left_mem (K : Subgroup G) (u l n m : ℕ) (h : u+l+n+m ≤ N)
    (a : twist s u l ∈ K) (b : twist s u (l+n+m) ∈ K)
    (c : twist s (u+l) (n+m) ∈ K) (d : twist s (u+l) m ∈ K)
    (e : twist s (u+l+m) n ∈ K) :
    MulAut.conj (roll s (u+l) n m) (twist s u (l+n)) ∈ K ↔ twist s u (l+m) ∈ K := by
  have f := roll_fixed H (u+l) n m u (u+l) h (by omega) (.inl (by omega)) (.inl le_rfl)
  rw [Nat.add_sub_cancel_left] at f
  have t := roll_residual H u l n m h
  simp only [residual,Nat.zero_add,Nat.add_zero,show twist s (u+l) 0 = 1 from rfl,
    mul_one,map_mul,map_inv,f,roll_twist H _ _ _ h] at t
  rw [show l+n+m = l+m+n by omega] at b
  rw [Nat.add_comm n m] at c
  rw [← K.mul_mem_cancel_left (K.inv_mem a),← K.mul_mem_cancel_right (K.inv_mem e),t,
    K.mul_mem_cancel_right d,K.mul_mem_cancel_right (K.inv_mem c),K.mul_mem_cancel_right b,
    K.inv_mem_iff]

theorem roll_right_mem (K : Subgroup G) (i n m q : ℕ) (h : q ≤ N) (hq : i+n+m ≤ q)
    (a : twist s i (q-i) ∈ K) (b : twist s (i+n+m) (q-(i+n+m)) ∈ K)
    (c : twist s i (n+m) ∈ K) (d : twist s i m ∈ K) (e : twist s (i+m) n ∈ K) :
    MulAut.conj (roll s i n m) (twist s (i+n) (q-(i+n))) ∈ K ↔
      twist s (i+m) (q-(i+m)) ∈ K := by
  have f : residual s i m 0 n ∈ K := by
    simp only [residual,Nat.zero_add,Nat.add_zero,show twist s (i+m) 0 = 1 from rfl,mul_one]
    rw [Nat.add_comm n m] at c
    exact K.mul_mem (K.mul_mem (K.inv_mem d) c) (K.inv_mem e)
  rw [show i+n+m = i+m+n by omega] at b
  rw [roll_tail H _ _ _ _ h hq,K.mul_mem_cancel_right (K.inv_mem f),K.mul_mem_cancel_left a,
    tailRatio,K.mul_mem_cancel_left b,K.inv_mem_iff]

/-- An exchange takes all the generators for the old cuts onto a generating
system for the new cuts. Test the two systems against any subgroup. -/
theorem roll_covers (K : Subgroup G) {U : Finset ℕ} {i n m : ℕ}
    (hi : i ∈ U) (hj : i+n+m ∈ U) (out : ∀ u ∈ U, u ≤ i ∨ i+n+m ≤ u)
    (bound : ∀ u ∈ U, u ≤ N) :
    Covers s (K.comap (MulAut.conj (roll s i n m)).toMonoidHom) (insert (i+n) U) ↔
      Covers s K (insert (i+m) U) := by
  have h := bound _ hj
  have j : i+m+n = i+n+m := by omega
  have hj' : i+m+n ∈ U := j.symm ▸ hj
  rw [covers_insert _ hi hj out,covers_insert _ hi hj' (by rw [j]; exact out)]
  have eq (u v : ℕ) (a : u ∈ U) (b : v ∈ U) :=
    roll_fixed H i n m u v h (bound v b) (out u a) (out v b)
  have main : Covers s (K.comap (MulAut.conj (roll s i n m)).toMonoidHom) U ↔ Covers s K U := by
    unfold Covers
    simp only [Subgroup.mem_comap,MulEquiv.coe_toMonoidHom]
    exact forall_congr' fun u => forall_congr' fun a => forall_congr' fun v =>
      forall_congr' fun b => forall_congr' fun _ => by rw [eq u v a b]
  rw [main]
  refine and_congr_right fun c => ?_
  simp only [Subgroup.mem_comap,MulEquiv.coe_toMonoidHom,roll_twist H i n m h,
    roll_second H i n m h,j]
  rw [and_left_comm]
  refine and_congr_right fun d => and_congr_right fun e => and_congr ?_ ?_
  · have g := c i hi _ hj (by omega)
    rw [show i+n+m-i = n+m by omega] at g
    refine forall_congr' fun u => forall_congr' fun a => forall_congr' fun l => ?_
    obtain ⟨k,rfl⟩ : ∃ k, i = u+k := ⟨i-u,by omega⟩
    rw [show u+k+n-u = k+n by omega,show u+k+m-u = k+m by omega]
    refine roll_left_mem H _ _ _ _ _ h ?_ ?_ g d e
    · simpa using c u a _ hi (by omega)
    · simpa only [show u+k+n+m-u = k+n+m by omega] using c u a _ hj (by omega)
  · refine forall_congr' fun q => forall_congr' fun a => forall_congr' fun l => ?_
    have g := c i hi _ hj (by omega)
    rw [show i+n+m-i = n+m by omega] at g
    exact roll_right_mem H _ _ _ _ _ (bound q a) l (c i hi q a (by omega))
      (c _ hj q a l) g d e

end CatLib.Frobenius.Disk.Intervals

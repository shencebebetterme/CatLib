/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 02:53:18 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MaskEndpoints
public import CatLib.FusionCategory.Frobenius.MaskTwists

/-! # Keeping the first k strands and putting them back -/

@[expose] public section
namespace CatLib.Frobenius.Disk.Mask
open ArtinBraid BraidPadding Intervals
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {n k : ℕ} (h : k ≤ n)

theorem initial_sum (h : k ≤ n) :
    ∑ j : Fin n, (if j.val < k then 1 else 0 : ℕ) = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have one : (1 : ℕ) = ∑ j : Fin n, if j = ⟨k,h⟩ then 1 else 0 := by simp
    calc
      _ = ∑ j : Fin n, ((if j.val < k then 1 else 0) +
          (if j = ⟨k,h⟩ then 1 else 0) : ℕ) := by
        apply Finset.sum_congr rfl
        intro j _
        simp only [Fin.ext_iff]
        split_ifs <;> omega
      _ = k+1 := by rw [Finset.sum_add_distrib,ih (by omega),← one]

def first (h : k ≤ n) : Mask n k where
  entry j := if j.val < k then 1 else 0
  le j := by split <;> omega
  total := initial_sum h

theorem first_count (i : ℕ) : (first h).count i = min i k := by
  refine Eq.trans ?_ (initial_sum (show min i k ≤ n by omega))
  apply Finset.sum_congr rfl
  intro j _
  simp only [first]
  split_ifs <;> omega

theorem first_bit (i : ℕ) : (first h).bit i = if i < k then 1 else 0 := by
  simp only [bit,first]
  split_ifs <;> omega

def put : GroupOn k →* GroupOn n :=
  place (strand_artin n) 0 k ((Nat.zero_add k).le.trans h)

theorem put_gen (i : Fin (k-1)) :
    put h (generator k i) = strand n i := by
  rw [put,placed _ _ _ _ i,Nat.zero_add]

theorem put_disk {g : GroupOn k} (a : DiskTwist g) : DiskTwist (put h g) := by
  apply back_twist_aux (n-k) k n (by omega) _ _ a
  intro i
  rw [put_gen,strand,dite_eq_left (by omega)]

theorem put_twist (i l : ℕ) (a : i+l ≤ k) :
    put h (twist (strand k) i l) = twist (strand n) i l := by
  rw [← (placed (strand_artin k) i l a).twist_map,← MonoidHom.comp_apply]
  apply Places.twist_map
  intro j
  rw [MonoidHom.comp_apply,placed _ _ _ _ j,strand,dite_eq_left (by omega),put_gen]

theorem put_laws (g : GroupOn k) :
    (first h).act (put h g) = first h ∧ (first h).cut (put h g) = g ∧
      ∀ j : Fin n, k ≤ j.val → endpointPerm n (put h g) j = j := by
  let p := first h
  let H : Subgroup (GroupOn k) := {
    carrier := {g | p.act (put h g) = p ∧ p.cut (put h g) = g ∧
      ∀ j : Fin n, k ≤ j.val → endpointPerm n (put h g) j = j}
    one_mem' := by simp [act_one]
    mul_mem' := by
      rintro a b ⟨u,v,w⟩ ⟨x,y,z⟩
      simp only [Set.mem_ofPred_eq]
      rw [map_mul,act_mul,cut_mul,x,u,v,y,map_mul]
      exact ⟨rfl,rfl,fun j hj => by rw [Equiv.Perm.mul_apply,z j hj,w j hj]⟩
    inv_mem' := by
      rintro a ⟨u,v,w⟩
      have e : p.act (put h a)⁻¹ = p := by
        calc
          _ = (p.act (put h a)).act (put h a)⁻¹ := congrArg (fun q => act q _) u.symm
          _ = p := by rw [← act_mul,inv_mul_cancel,act_one]
      simp only [Set.mem_ofPred_eq]
      rw [map_inv,cut_inv,e,v,map_inv]
      exact ⟨rfl,rfl,fun j hj => by
        nth_rw 1 [← w j hj]; rw [← Equiv.Perm.mul_apply,inv_mul_cancel]; rfl⟩ }
  have le : ⊤ ≤ H := by
    rw [← show Subgroup.closure (Set.range (generator k)) = ⊤ by
      rw [generator,PresentedGroup.closure_range_of]]
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i,rfl⟩
    have hi : i.val+1 < n := by omega
    refine ⟨?_,?_,?_⟩
    · apply Mask.ext
      intro j
      simp only [put_gen,act,swap_perm _ hi,Equiv.symm_swap,Equiv.swap_apply_def,p,first]
      split_ifs <;> simp_all only [Fin.ext_iff] <;> omega
    · rw [put_gen,cut_strand _ hi,move,show p = first h from rfl,first_count,first_bit,first_bit,
        min_eq_left (by omega),cross,ite_eq_left (by simp [show i.val < k by omega,
          show i.val+1 < k by omega]),strand,dite_eq_left (by omega)]
    intro j hj
    rw [put_gen,swap_perm _ hi,Equiv.swap_apply_of_ne_of_ne] <;>
      simp only [ne_eq,Fin.ext_iff] <;> omega
  exact le (Subgroup.mem_top g)

end CatLib.Frobenius.Disk.Mask

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 02:52:11 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MaskAction

/-! # Endpoint permutations after deleting strands -/

@[expose] public section
namespace CatLib.Frobenius.Disk.Mask
open ArtinBraid BraidPadding
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {n k : ℕ} (p : Mask n k)

theorem transport (g : GroupOn n) (i : Fin n) :
    (p.act g).entry (endpointPerm n g i) = p.entry i := by simp [act]

theorem retained {x : Fin n} (h : p.entry x = 1) : p.count x < k := by
  have := p.bound (x.val+1)
  rw [next,bit,dite_eq_left x.isLt] at this
  change p.count x + p.entry x ≤ k at this
  omega

private theorem compressed {i : ℕ} (y : Fin k)
    (a : p.bit i = 1) (b : p.bit (i+1) = 1) :
    (endpointPerm k (p.move i) y).val =
      if y.val = p.count i then p.count i+1
      else if y.val = p.count i+1 then p.count i else y.val := by
  have h := p.bound (i+2)
  rw [next,next,a,b] at h
  rw [move,cross,ite_eq_left ⟨a,b⟩,swap_perm _ (by omega),Equiv.swap_apply_def]
  simp only [Fin.ext_iff]
  split_ifs <;> rfl

private theorem strand_index {i : ℕ} (hi : i+1 < n) (x : Fin n) (h : p.entry x = 1)
    (y : Fin k) (e : y.val = p.count x) :
    (endpointPerm k (p.cut (strand n i)) y).val =
      (p.act (strand n i)).count (endpointPerm n (strand n i) x) := by
  have u : p.bit x = 1 := by simp [bit,h]
  rw [cut_strand _ hi,swap_perm _ hi,Equiv.swap_apply_def]
  split_ifs with a b
  · have xi : x.val = i := congrArg Fin.val a
    rw [xi] at e u
    rw [swap_mid _ hi]
    rcases p.small (i+1) with z|z
    · simp [move,cross,z,e]
    rw [compressed p y u z,ite_eq_left e,z]
  · have xi : x.val = i+1 := congrArg Fin.val b
    rw [xi] at e u
    rw [next] at e
    rw [swap_count _ hi (by simp)]
    rcases p.small i with z|z
    · simp [move,cross,z,e]
    rw [compressed p y z u]
    dsimp only
    split_ifs <;> omega
  have ne : x.val ≠ i := fun h => a (Fin.ext h)
  have ne' : x.val ≠ i+1 := fun h => b (Fin.ext h)
  rw [swap_count _ hi ne']
  by_cases d : p.bit i = 1 ∧ p.bit (i+1) = 1
  · rw [compressed p y d.1 d.2]
    have sep : y.val < p.count i ∨ p.count i+1 < y.val := by
      rcases lt_or_ge x.val i with l|l
      · have t := p.mono (by omega : x.val+1 ≤ i)
        rw [next] at t
        omega
      have t := p.mono (by omega : i+2 ≤ x.val)
      rw [next,next] at t
      omega
    split_ifs <;> omega
  simp [move,cross,d,e]

theorem cut_index (g : GroupOn n) (x : Fin n) (h : p.entry x = 1)
    (y : Fin k) (e : y.val = p.count x) :
    (endpointPerm k (p.cut g) y).val = (p.act g).count (endpointPerm n g x) := by
  let H : Subgroup (GroupOn n) := {
    carrier := {g | ∀ (q : Mask n k) (i : Fin n), q.entry i = 1 → ∀ j : Fin k,
      j.val = q.count i → (endpointPerm k (q.cut g) j).val = (q.act g).count (endpointPerm n g i)}
    one_mem' := by
      intro q i _ j a
      rw [act_one,cut_one,map_one,map_one]
      exact a
    mul_mem' := by
      intro a b ha hb q i hi j hj
      rw [cut_mul,map_mul,Equiv.Perm.mul_apply,act_mul,map_mul,Equiv.Perm.mul_apply]
      exact ha _ _ ((transport q b i).trans hi) _ (hb q i hi j hj)
    inv_mem' := by
      intro a ha q i hi j hj
      rw [cut_inv,map_inv]
      let z := endpointPerm n a⁻¹ i
      have hz := (transport q a⁻¹ i).trans hi
      let t : Fin k := ⟨_,retained _ hz⟩
      have eq := ha _ z hz t rfl
      rw [← act_mul,mul_inv_cancel,act_one] at eq
      have az : endpointPerm n a z = i := by
        unfold z
        rw [← Equiv.Perm.mul_apply,← map_mul,mul_inv_cancel,map_one]; rfl
      rw [az,← hj] at eq
      have E : endpointPerm k ((q.act a⁻¹).cut a) t = j := Fin.ext eq
      rw [← E,← Equiv.Perm.mul_apply,inv_mul_cancel]
      rfl }
  have le : ⊤ ≤ H := by
    rw [← show Subgroup.closure (Set.range (generator n)) = ⊤ by
      rw [generator,PresentedGroup.closure_range_of]]
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i,rfl⟩ q x hx y hy
    have a := strand_index q (by omega : i.val+1 < n) x hx y hy
    rwa [strand,dite_eq_left (by omega)] at a
  exact le (Subgroup.mem_top g) p x h y e

end CatLib.Frobenius.Disk.Mask

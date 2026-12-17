/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 03:12:46 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ProfileStabilizer

/-! # Lifting permutations of discarded strands away from the section -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk.Mask
open ArtinBraid BraidPadding
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {n k : ℕ} (h : k ≤ n)

private def Supported (π : Equiv.Perm (Fin n)) : Prop :=
  ∃ b : GroupOn n, endpointPerm n b = π ∧ (first h).act b = first h ∧
    (first h).cut b = 1 ∧ ∀ g, Commute b (put h g)

private theorem times {π τ : Equiv.Perm (Fin n)} (a : Supported h π) (b : Supported h τ) :
    Supported h (π*τ) := by
  obtain ⟨x,rfl,u,v,w⟩ := a
  obtain ⟨y,rfl,e,f,g⟩ := b
  exact ⟨x*y,map_mul _ _ _,by rw [act_mul,e,u],by rw [cut_mul,e,v,f,one_mul],
    fun t => (w t).mul_left (g t)⟩

private theorem single {i j : Fin n} (a : k ≤ i.val) (b : j.val = i.val+1) :
    Supported h (Equiv.swap i j) := by
  have hi : i.val+1 < n := by omega
  have e : endpointPerm n (strand n i) = Equiv.swap i j := by
    rw [swap_perm _ hi,show (⟨i.val+1,hi⟩ : Fin n) = j from Fin.ext b.symm]
  refine ⟨strand n i,e,?_,?_,?_⟩
  · apply Mask.ext
    intro t
    simp only [act,e,Equiv.symm_swap,Equiv.swap_apply_def,first]
    split_ifs <;> grind
  · rw [cut_strand _ hi]
    simp [move,cross,first_bit,not_lt.mpr a]
  apply commute_all
  intro t
  rw [put_gen]
  exact ((strand_artin n).far _ _ (by omega) hi).symm

private theorem transposition {i j : Fin n} (a : k ≤ i.val) (b : i ≤ j) :
    Supported h (Equiv.swap i j) := by
  rcases b.eq_or_lt with e|e
  · subst j
    rw [Equiv.swap_self]
    exact ⟨1,map_one _,act_one _,cut_one _,fun _ => Commute.one_left _⟩
  by_cases adj : j.val = i.val+1
  · exact single h a adj
  let m : Fin n := ⟨j.val-1,by omega⟩
  have im : i < m := Fin.lt_def.mpr (by dsimp [m]; omega)
  have mj : j.val = m.val+1 := by dsimp [m]; omega
  have t := single h (i := m) (j := j) (by omega) mj
  have u := transposition a im.le
  rw [Equiv.swap_comm i j,← Equiv.swap_mul_swap_mul_swap im.ne e.ne]
  exact times h (times h t u) t
termination_by j.val
decreasing_by omega

private theorem support (r : ℕ) (hr : k ≤ r) (π : Equiv.Perm (Fin n))
    (fix : ∀ i : Fin n, i.val < r → π i = i) : Supported h π := by
  by_cases lt : r < n
  · let i : Fin n := ⟨r,lt⟩
    have ge : ∀ t : Fin n, r ≤ t.val → r ≤ (π t).val := by
      intro t ht
      by_contra! l
      have eq : π t = t := π.injective (fix _ l)
      omega
    let j := π i
    have ij : i ≤ j := ge i le_rfl
    let s := Equiv.swap i j
    have nextFix (t : Fin n) (ht : t.val < r+1) : (s*π) t = t := by
      rw [Equiv.Perm.mul_apply]
      by_cases e : t = i
      · subst t; exact Equiv.swap_apply_right i j
      have l : t.val < r := by have : t.val ≠ r := fun a => e (Fin.ext a); omega
      rw [fix t l]
      exact Equiv.swap_apply_of_ne_of_ne e (by have : r ≤ j.val := ij; omega)
    have small := support (r+1) (by omega) (s*π) nextFix
    have u := times h (transposition h (i := i) hr ij) small
    rwa [← mul_assoc,show s = Equiv.swap i j from rfl,Equiv.swap_mul_self,one_mul] at u
  have e : π = 1 := Equiv.ext fun i => fix i (by omega)
  rw [e]
  exact ⟨1,map_one _,act_one _,cut_one _,fun _ => Commute.one_left _⟩
termination_by n-r

theorem tail_lift (π : Equiv.Perm (Fin n)) (fix : ∀ i : Fin n, i.val < k → π i = i) :
    ∃ b : GroupOn n, endpointPerm n b = π ∧ (first h).cut b = 1 ∧
      ∀ g, Commute b (put h g) := by
  obtain ⟨b,e,_,c,t⟩ := support h k le_rfl π fix
  exact ⟨b,e,c,t⟩

end CatLib.Frobenius.Disk.Mask

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 03:31:13 +08:00
-/
module

public import CatLib.Modular.Transitive.SineWeight
public import CatLib.Models.SlTwo.EvenFusion

/-! # Characters of the even rank-one fusion table at prime level -/

@[expose] public section
noncomputable section
namespace CatLib.Transitive
open AddChar SlTwo
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {p k : ℕ} [Fact p.Prime] (ψ : AddChar (ZMod p) ℂ)

def cosine (a : ZMod p) : ℂ := ψ (2*a) + ψ (-(2*a))

theorem cosine_neg (a : ZMod p) : cosine ψ (-a) = cosine ψ a := by
  simp [cosine,add_comm]

theorem product (a b : ZMod p) :
    sine ψ a * sine ψ b = cosine ψ (a+b) - cosine ψ (a-b) := by
  rw [sine,sine,cosine,cosine,sub_mul,mul_sub,mul_sub]
  simp_rw [← map_add_eq_mul]
  rw [show 2*a + -(2*b) = 2*(a-b) by ring,show -(2*a) + 2*b = -(2*(a-b)) by ring,
    show -(2*a) + -(2*b) = -(2*(a+b)) by ring,mul_add]
  ring

theorem full_character (kp : k+2 = p) (i j : Weight k) :
    sine ψ (i.val+1) * sine ψ (j.val+1) =
      ∑ m : Weight k, (fusion k i j m : ℂ) * (sine ψ (m.val+1) * sine ψ 1) := by
  let a := max i.val j.val
  let b := min i.val j.val
  let L := a-b
  let n := min b (k-a)+1
  let f (s : ℕ) := sine ψ (s+1) * sine ψ 1
  have sum : (∑ m : Weight k, (fusion k i j m : ℂ) * f m.val) =
      ∑ t ∈ Finset.range n, f (L+2*t) := by
    rw [← show (∑ m : Weight k, if fusion k i j m = 1 then f m.val else 0) = _
      from sum_fusion_eq_range k i j f]
    apply Finset.sum_congr rfl
    intro m _
    rw [fusion_eq_ite]
    split <;> simp
  have step (t : ℕ) : f (L+2*t) =
      cosine ψ (↑(L+2*(t+1) : ℕ)) - cosine ψ (↑(L+2*t : ℕ)) := by
    unfold f
    rw [product]
    push_cast
    congr 2 <;> ring
  have low : cosine ψ (i.val+1-(j.val+1)) = cosine ψ (L:ZMod p) := by
    rcases le_total i.val j.val with h|h
    · rw [show L = j.val-i.val by unfold L a b;omega,Nat.cast_sub h,
        show (i.val:ZMod p)+1-(j.val+1) = -(j.val-i.val:ZMod p) by ring,cosine_neg]
    rw [show L = i.val-j.val by unfold L a b;omega,Nat.cast_sub h]
    congr 1;ring
  have high : cosine ψ (i.val+1+(j.val+1)) = cosine ψ (↑(L+2*n : ℕ)) := by
    by_cases h : i.val+j.val ≤ k
    · rw [show L+2*n = i.val+j.val+2 by unfold L n a b;omega]
      push_cast
      congr 1;ring
    have e : (L+2*n)+(i.val+j.val+2) = 2*p := by unfold L n a b;omega
    have c := congrArg (Nat.cast (R := ZMod p)) e
    rw [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,mul_zero] at c
    rw [eq_neg_of_add_eq_zero_left c,cosine_neg]
    push_cast
    congr 1;ring
  rw [product,low,high,sum]
  simp_rw [step]
  simpa only [mul_zero,add_zero] using
    (Finset.sum_range_sub (fun t => cosine ψ (↑(L+2*t : ℕ))) n).symm

def q (k : ℕ) (i : Fin (k/2+1)) : ℂ := sine ψ ((evenWeight k i).val+1) / sine ψ 1

theorem even_character (kp : k+2 = p) (i j : Fin (k/2+1)) :
    q ψ k i * q ψ k j = ∑ m, (evenTable k i j m : ℂ) * q ψ k m := by
  let a := evenWeight k i
  let b := evenWeight k j
  let F (m : Weight k) := (fusion k a b m : ℂ) * (sine ψ (m.val+1) / sine ψ 1)
  have eq : (∑ m : Weight k, F m) = ∑ m, (evenTable k i j m : ℂ) * q ψ k m := by
    change _ = ∑ m, F (evenWeight k m)
    rw [← Finset.sum_map]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro m _ h
    have zero : fusion k a b m = 0 := by
      by_contra ne
      exact h (mem_evenWeight_image.mpr (even_output
        (mem_evenWeight_image.mp (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩))
        (mem_evenWeight_image.mp (Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩)) ne))
    simp [F,zero]
  rw [← eq,q,q,div_mul_div_comm,full_character ψ kp,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro m _
  unfold F a b
  by_cases e : sine ψ 1 = 0
  · simp [e]
  field_simp

end CatLib.Transitive

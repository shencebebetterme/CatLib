/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 05:03:49 +08:00
-/
module

public import CatLib.Modular.GroupPresentation

/-! # The theta subgroup of SL₂(ℤ)

Extend an action on one copy of H to a modular action on three copies
by permuting them as the modular group permutes the three points of
the projective line over the two-element field.
-/
@[expose] public section
noncomputable section
namespace CatLib.ThetaGroup
open Matrix Matrix.SpecialLinearGroup ModularGroup
open scoped MatrixGroups
variable {H : Type*} [Group H]
local notation "Ω" => Fin 3 × H

abbrev theta : Subgroup SL(2,ℤ) := Subgroup.closure {S,T^2}

def inversion : theta := ⟨S,Subgroup.subset_closure (Set.mem_insert _ _)⟩
def shift : theta := ⟨T^2,Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)⟩

private def a (s : H) : Equiv.Perm Ω where
  toFun z := ![(0,s*z.2),(2,z.2),(1,s^2*z.2)] z.1
  invFun z := ![(0,s⁻¹*z.2),(2,(s^2)⁻¹*z.2),(1,z.2)] z.1
  left_inv := by rintro ⟨i,x⟩; fin_cases i <;> simp
  right_inv := by rintro ⟨i,x⟩; fin_cases i <;> simp

private def b (s t : H) : Equiv.Perm Ω where
  toFun z := ![(1,z.2),(0,t*z.2),(2,(s*t)⁻¹*z.2)] z.1
  invFun z := ![(1,t⁻¹*z.2),(0,z.2),(2,(s*t)*z.2)] z.1
  left_inv := by rintro ⟨i,x⟩; fin_cases i <;> simp [mul_assoc]
  right_inv := by rintro ⟨i,x⟩; fin_cases i <;> simp [mul_assoc]

private theorem a_sq (s : H) (z : Ω) : (a s ^ 2) z = (z.1,s^2*z.2) := by
  rcases z with ⟨i,x⟩
  fin_cases i <;> simp [sq,a,mul_assoc]

private theorem cube (s t : H) (c : Commute (s^2) t) :
    (a s * b s t)^3 = a s ^ 2 := by
  have e : t * s * s = s * s * t := by simpa [sq,mul_assoc] using c.symm.eq
  ext1 z
  rw [a_sq]
  rcases z with ⟨i,x⟩
  fin_cases i <;> simp [pow_succ, a,b,mul_assoc] <;> group <;> rw [e] <;> group

theorem exists_hom (s t : H) (four : s^4 = 1) (c : Commute (s^2) t) :
    ∃ ρ : theta →* H, ρ inversion = s ∧ ρ shift = t := by
  have h : a s ^ 4 = 1 := by
    ext1 z
    rw [show 4 = 2+2 from rfl,pow_add,Equiv.Perm.mul_apply,a_sq,a_sq]
    simp [← mul_assoc,← pow_add,four]
  obtain ⟨ρ,hs,ht⟩ := ModularGroupPresentation.exists_hom (a s) (b s t) h (cube s t c)
  have act (g : SL(2,ℤ)) (hg : g ∈ theta) : ∃ u : H, ∀ x : H, ρ g (0,x) = (0,u*x) := by
    induction hg using Subgroup.closure_induction with
    | mem g m =>
      rcases m with rfl|m
      · exact ⟨s,fun x => by rw [hs]; rfl⟩
      obtain rfl : g = T^2 := Set.mem_singleton_iff.mp m
      exact ⟨t,fun x => by rw [map_pow,ht,sq]; rfl⟩
    | one => exact ⟨1,fun x => by simp⟩
    | mul g k _ _ i j =>
      obtain ⟨u,a⟩ := i
      obtain ⟨v,b⟩ := j
      exact ⟨u*v,fun x => by rw [map_mul,Equiv.Perm.mul_apply,b,a,mul_assoc]⟩
    | inv g _ i =>
      obtain ⟨u,a⟩ := i
      exact ⟨u⁻¹,fun x => by apply (ρ g).injective; rw [map_inv,← Equiv.Perm.mul_apply,mul_inv_cancel,
        Equiv.Perm.one_apply,a,mul_inv_cancel_left]⟩
  let f (g : theta) := (ρ g.val (0,1)).2
  have spec (g : theta) (x : H) : ρ g.val (0,x) = (0,f g * x) := by
    obtain ⟨u,hu⟩ := act _ g.property
    simp [f,hu]
  let m : theta →* H := MonoidHom.mk' f (by
    intro g k
    change (ρ (g.val * k.val) (0,1)).2 = _
    rw [map_mul,Equiv.Perm.mul_apply,spec k,spec g,mul_one])
  refine ⟨m,?_,?_⟩
  · change (ρ S (0,1)).2 = s
    rw [hs]
    exact mul_one _
  change (ρ (T^2) (0,1)).2 = t
  rw [map_pow,ht,sq]
  exact mul_one _

end CatLib.ThetaGroup
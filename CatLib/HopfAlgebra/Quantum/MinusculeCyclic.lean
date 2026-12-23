/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 05:16:26 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.Minuscule

/-! # Cyclicity and separation in the ordinary minuscule representation -/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.MinusculeOrbit
open Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {ι Ω k : Type*} [Field k] [Fintype Ω] (D : Datum k ι) (o : MinusculeOrbit D.A Ω)
local notation "B" => Pi.basisFun k Ω
local notation "ρ" => o.action D

theorem step_at (r : ℤ) (i : ι) (x : Ω → k) (a : Ω) :
    o.step k r i x a = if o.label a i = -r then x (o.reflect i a) else 0 := by
  rw [← (B).sum_repr x]
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,step_basis]
  split
  next h =>
    refine Finset.sum_congr rfl fun b _ => ?_
    have e : o.reflect i b = a ↔ b = o.reflect i a := by
      constructor
      · rintro rfl; exact (o.reflect_twice D i b).symm
      rintro rfl; exact o.reflect_twice D i a
    by_cases t : b = o.reflect i a
    · subst b
      simp [coord_self,h,reflect_twice,Pi.basisFun_apply]
    have ne := mt e.mp t
    split <;> simp [Pi.basisFun_apply,Pi.single_eq_of_ne (Ne.symm t),Pi.single_eq_of_ne (Ne.symm ne)]
  next h =>
    refine Finset.sum_eq_zero fun b _ => ?_
    split
    next hb =>
      have ne : a ≠ o.reflect i b := by
        rintro rfl
        exact h ((o.coord_self D i b).trans (congrArg Neg.neg hb))
      simp [Pi.basisFun_apply,Pi.single_eq_of_ne ne]
    simp

theorem ordinary_step (i : ι) (a : Ω) :
    ∃ r : U D, ρ r (B a) = B (o.reflect i a) ∧
      ∀ x, ρ r x (o.reflect i a) = x a := by
  have b := o.bound a i
  rcases show o.label a i = -1 ∨ o.label a i = 0 ∨ o.label a i = 1 by omega with e|e|e
  · refine ⟨E D i,?_,fun x => ?_⟩
    · rw [E,action_gen,generator,step_basis,ite_eq_left e]
    rw [E,action_gen,generator,step_at,coord_self,e,reflect_twice,ite_eq_left rfl]
  · have t : o.reflect i a = a := by
      apply o.label.injective
      funext j
      simp [o.coord,e]
    exact ⟨1,by simp [t],fun x => by simp [t]⟩
  refine ⟨F D i,?_,fun x => ?_⟩
  · rw [F,action_gen,generator,step_basis,ite_eq_left e]
  rw [F,action_gen,generator,step_at,coord_self,e,reflect_twice,ite_eq_left rfl]

variable (a : Ω)
    (connected : ∀ p : Ω → Prop, p a → (∀ i b, p b → p (o.reflect i b)) → ∀ b, p b)
include connected

theorem ordinary_cyclic (y : Ω → k) : ∃ r, ρ r (B a) = y := by
  let p := fun b => ∃ r, ρ r (B a) = B b
  have step (i : ι) (b : Ω) (hb : p b) : p (o.reflect i b) := by
    obtain ⟨r,hr⟩ := hb
    obtain ⟨s,hs,_⟩ := o.ordinary_step D i b
    exact ⟨s * r, by rw [map_mul,End.mul_apply,hr,hs]⟩
  choose r hr using connected p ⟨1,by simp⟩ step
  exact ⟨∑ b, (B).repr y b • r b, by
    simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,hr]
    exact (B).sum_repr y⟩

theorem ordinary_separates (y : Ω → k) (zero : ∀ r, ρ r y a = 0) : y = 0 := by
  let p := fun b => ∀ r, ρ r y b = 0
  have step (i : ι) (b : Ω) (hb : p b) : p (o.reflect i b) := by
    obtain ⟨s,_,hs⟩ := o.ordinary_step D i (o.reflect i b)
    intro r
    rw [← hs (ρ r y),reflect_twice,← End.mul_apply,← map_mul]
    exact hb _
  funext b
  simpa using connected p zero step b 1

end CatLib.QuantumGroup.MinusculeOrbit

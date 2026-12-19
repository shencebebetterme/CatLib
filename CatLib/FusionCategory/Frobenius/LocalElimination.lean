/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 07:40:58 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.OrbitLocalTrace

/-! # Elimination with coefficients vanishing at a finite place

The coefficients can be fractional algebraic numbers. Clearing a
pivot preserves local vanishing and the coefficient field.
-/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower.OrbitDegree
open Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

local notation "Zbar" => integralClosure ℤ ℂ
variable {P : Ideal (Zbar)} {H : IntermediateField ℚ ℂ} {u v : ℂ}

theorem Vanishes.zero (pr : P.IsPrime) : Vanishes P 0 :=
  ⟨1,fun m => pr.ne_top (P.eq_top_of_isUnit_mem m isUnit_one),0,P.zero_mem,by simp⟩

theorem Vanishes.add (pr : P.IsPrime) (hu : Vanishes P u) (hv : Vanishes P v) :
    Vanishes P (u+v) := by
  obtain ⟨a,ha,b,hb,e⟩ := hu
  obtain ⟨c,hc,f,hf,g⟩ := hv
  refine ⟨a*c,fun t => (pr.mem_or_mem t).elim ha hc,c*b+a*f,
    P.add_mem (P.mul_mem_left _ hb) (P.mul_mem_left _ hf),?_⟩
  simp only [Subalgebra.coe_mul,Subalgebra.coe_add]
  linear_combination (c : ℂ) * e + (a : ℂ) * g

theorem Vanishes.product (pr : P.IsPrime) (hu : Vanishes P u) (hv : Vanishes P v) :
    Vanishes P (u*v) := by
  obtain ⟨a,ha,b,hb,e⟩ := hu
  obtain ⟨c,hc,f,_,g⟩ := hv
  refine ⟨a*c,fun t => (pr.mem_or_mem t).elim ha hc,b*f,P.mul_mem_right _ hb,?_⟩
  rw [Subalgebra.coe_mul,Subalgebra.coe_mul,mul_mul_mul_comm,e,g]

theorem Vanishes.pivot (pr : P.IsPrime) (hu : Vanishes P u) :
    1-u ≠ 0 ∧ ∀ v, Vanishes P v → Vanishes P ((1-u)⁻¹*v) := by
  obtain ⟨a,ha,b,hb,e⟩ := hu
  have nz : a-b ∉ P := fun m => ha (by simpa using P.add_mem m hb)
  have eq : ((a-b : Zbar) : ℂ) = a * (1-u) := by rw [Subalgebra.coe_sub,mul_sub,mul_one,e]
  have ne : 1-u ≠ 0 := by
    intro z
    rw [z,mul_zero] at eq
    have zero : a-b = 0 := Subtype.ext eq
    exact nz (zero.symm ▸ P.zero_mem)
  refine ⟨ne,?_⟩
  rintro v ⟨c,hc,f,hf,g⟩
  refine ⟨(a-b)*c,fun t => (pr.mem_or_mem t).elim nz hc,a*f,P.mul_mem_left _ hf,?_⟩
  rw [Subalgebra.coe_mul,Subalgebra.coe_mul,eq,← g]
  field_simp

/-- If every row is a combination with locally vanishing coefficients
modulo a stable space, all the rows belong to that space. -/
theorem local_elimination {J : Type*} (pr : P.IsPrime) (L : Submodule ℚ ℂ)
    (stable : ∀ t ∈ H, ∀ z ∈ L, t*z ∈ L)
    (v : J → ℂ) (S : Finset J)
    (rows : ∀ i ∈ S, ∃ c : J → ℂ, (∀ j ∈ S, c j ∈ H ∧ Vanishes P (c j)) ∧
      v i - ∑ j ∈ S, c j * v j ∈ L) :
    ∀ i ∈ S, v i ∈ L := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    obtain ⟨c,hc,e⟩ := rows a (mem_insert_self ..)
    rw [sum_insert ha] at e
    have ca := hc _ (mem_insert_self ..)
    obtain ⟨ne,div⟩ := ca.2.pivot pr
    let r := fun i => (1-c a)⁻¹*c i
    have hr (i : J) (hi : i ∈ S) : r i ∈ H ∧ Vanishes P (r i) := by
      obtain ⟨m,w⟩ := hc i (mem_insert_of_mem hi)
      exact ⟨H.mul_mem (H.inv_mem (H.sub_mem H.one_mem ca.1)) m,div _ w⟩
    have eq : v a - ∑ j ∈ S, r j * v j ∈ L := by
      have e' : (1-c a)*v a - ∑ j ∈ S, c j * v j ∈ L := by
        rw [sub_mul,one_mul,sub_sub]
        exact e
      have h := stable _ (H.inv_mem (H.sub_mem H.one_mem ca.1)) _ e'
      rw [mul_sub,inv_mul_cancel_left₀ ne,mul_sum] at h
      simpa only [r,mul_assoc] using h
    have rest : ∀ i ∈ S, v i ∈ L := by
      apply ih
      intro i hi
      obtain ⟨b,hb,g⟩ := rows i (mem_insert_of_mem hi)
      rw [sum_insert ha] at g
      have ba := hb a (mem_insert_self ..)
      refine ⟨fun j => b j + b a * r j,fun j hj => ?_,?_⟩
      · obtain ⟨m,w⟩ := hb j (mem_insert_of_mem hj)
        exact ⟨H.add_mem m (H.mul_mem ba.1 (hr j hj).1),
          w.add pr (ba.2.product pr (hr j hj).2)⟩
      · have h := L.add_mem g (stable _ ba.1 _ eq)
        simp only [add_mul,mul_assoc,sum_add_distrib,← mul_sum]
        convert h using 1
        ring
    intro i hi
    rcases mem_insert.mp hi with rfl|mem
    · exact (L.sub_mem_iff_left (L.sum_mem fun j hj =>
        stable _ (hr j hj).1 _ (rest j hj))).mp eq
    · exact rest i mem

end CatLib.Frobenius.Tower.OrbitDegree

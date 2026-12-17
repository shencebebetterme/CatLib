/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 00:21:49 +08:00
-/
module

public import CatLib.NumberTheory.CyclotomicProjection
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.RingTheory.PowerBasis

/-! # The extremal linear functional at conductor forty

The rational trace and the two functionals selecting the two embeddings
of √10 are specified on the first sixteen powers of a primitive root.
The remaining powers follow from its cyclotomic polynomial.
-/

@[expose] public section
noncomputable section
namespace CatLib.FortiethRootBound
open Polynomial
open scoped BigOperators

private theorem prescribe {z : ℂ} (prim : IsPrimitiveRoot z 40) (v : Fin 16 → ℚ) :
    ∃ f : ℂ →ₗ[ℚ] ℚ, ∀ i : Fin 16, f (z^(i:ℕ))=v i := by
  have deg : (minpoly ℚ z).natDegree=16 := by
    rw [←cyclotomic_eq_minpoly_rat prim (by decide),natDegree_cyclotomic]
    decide
  have li : LinearIndependent ℚ (fun i : Fin 16 => z^(i:ℕ)) := by
    rw [←deg]
    exact linearIndependent_pow (K:=ℚ) z
  let B := Module.Basis.span li
  let F := B.constr ℚ v
  obtain ⟨f,hf⟩ := F.exists_extend
  refine ⟨f,fun i => ?_⟩
  have step := LinearMap.congr_fun hf (B i)
  change f ((B i : _) : ℂ)=(B.constr ℚ v) (B i) at step
  rw [Module.Basis.constr_basis] at step
  simpa [B] using step

private theorem relations {z : ℂ} (prim : IsPrimitiveRoot z 40) :
    z^20= -1 ∧ z^16=z^12-z^8+z^4-1 := by
  have sq : (z^20)^2=1 := by rw [←pow_mul]; exact prim.pow_eq_one
  have neg : z^20= -1 := (sq_eq_one_iff.mp sq).resolve_left
    (fun h => (by decide : ¬40∣20) (prim.dvd_of_pow_eq_one 20 h))
  refine ⟨neg,?_⟩
  have nz : z^4+1≠0 := by
    intro h
    apply (by decide : ¬40∣8) (prim.dvd_of_pow_eq_one 8 ?_)
    calc z^8=(z^4)^2 := by ring
         _=1 := by rw [show z^4= -1 by linear_combination h]; norm_num
  have prod : (z^16-(z^12-z^8+z^4-1))*(z^4+1)=0 := by linear_combination neg
  exact sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_right nz)

private def firstBlock (v : Fin 16 → ℚ) (j : ℕ) : ℚ :=
  if h : j<16 then v ⟨j,h⟩ else
    v ⟨12+j%4,by omega⟩ - v ⟨8+j%4,by omega⟩ + v ⟨4+j%4,by omega⟩ - v ⟨j%4,by omega⟩

private def coordinate (v : Fin 16 → ℚ) (j : ℕ) : ℚ :=
  if j%40<20 then firstBlock v (j%40) else -firstBlock v (j%40-20)

private theorem eval_powers {z : ℂ} (prim : IsPrimitiveRoot z 40) (v : Fin 16 → ℚ)
    (f : ℂ →ₗ[ℚ] ℚ) (vals : ∀ i : Fin 16, f (z^(i:ℕ))=v i) (j : ℕ) :
    f (z^j)=coordinate v j := by
  obtain ⟨neg,cycl⟩ := relations prim
  have small (k : ℕ) (hk : k<20) : f (z^k)=firstBlock v k := by
    unfold firstBlock
    split
    · exact vals ⟨k,‹_›⟩
    · let i := k%4
      have bound : i<4 := Nat.mod_lt _ (by decide)
      have hk' : k=16+i := by dsimp [i]; omega
      have red : z^k=z^(12+i)-z^(8+i)+z^(4+i)-z^i := by
        rw [hk',pow_add,cycl]; simp only [pow_add]; ring
      rw [red,map_sub,map_add,map_sub]
      rw [vals ⟨12+i,by omega⟩,vals ⟨8+i,by omega⟩,vals ⟨4+i,by omega⟩,vals ⟨i,by omega⟩]
  have red : z^j=z^(j%40) := by
    conv_lhs => rw [←Nat.mod_add_div j 40,pow_add,pow_mul,prim.pow_eq_one,one_pow,mul_one]
  rw [red]
  unfold coordinate
  split
  · exact small _ ‹_›
  · let k := j%40-20
    have bk : k<20 := by dsimp [k]; omega
    have eq : j%40=20+k := by dsimp [k]; omega
    calc f (z^(j%40))=f (-(z^k)) := by rw [eq,pow_add,neg,neg_one_mul]
         _= -firstBlock v (j%40-20) := by rw [map_neg,small k bk]

/-- Coefficients of the normalized rational trace on the power basis. -/
private def traceValues : Fin 16 → ℚ := ![1,0,0,0,1/4,0,0,0,-1/4,0,0,0,1/4,0,0,0]

/-- The signs select the two conjugate quadratic embeddings. -/
private def sharpValues (s : ℚ) : Fin 16 → ℚ :=
  ![-1,-s,0,-s,-1/4,0,0,s,1/4,-s,0,s,-1/4,-s,0,0]

private theorem all_powers : ∀ s : Bool, ∀ j : Fin 40,
    let v := sharpValues (if s then 1 else -1)
    |coordinate v j|≤1 ∧
    (coordinate v j=1 → coordinate traceValues (2*(j:ℕ))= -coordinate traceValues j) := by
  decide +kernel

private def radical (z : ℂ) : ℂ := -(z^15)+(z^9+z^9)-(z^7+z^7)-z^5+(z^3+z^3)+(z^1+z^1)

private theorem radical_sq {z : ℂ} (prim : IsPrimitiveRoot z 40) : (radical z)^2=10 := by
  simp only [radical]
  linear_combination (z^14+z^10-4*z^8+4*z^6-2*z^4+4*z^2-10)*(relations prim).2

private theorem eval_radical {z : ℂ} (f : ℂ →ₗ[ℚ] ℚ) (v : Fin 16 → ℚ)
    (vals : ∀ i : Fin 16, f (z^(i:ℕ))=v i) :
    f (radical z)= -(v 15)+2*v 9-2*v 7-v 5+2*v 3+2*v 1 := by
  have a (i : ℕ) (h : i<16) : f (z^i)=v ⟨i,h⟩ := vals ⟨i,h⟩
  simp only [radical,map_add,map_sub,map_neg]
  rw [a 15 (by decide),a 9 (by decide),a 7 (by decide),a 5 (by decide),a 3 (by decide),a 1 (by decide)]
  change -(v 15)+(v 9+v 9)-(v 7+v 7)-v 5+(v 3+v 3)+(v 1+v 1)=_
  ring

/-- The supporting functional at the endpoint −2−2√10. On every fortieth
root attaining equality, the trace of its square is minus its trace. -/
theorem extremal_functionals (r : ℂ) (hr : r^2=10) :
    ∃ f t : ℂ →ₗ[ℚ] ℚ, f 1= -1 ∧ f r= -8 ∧ t 1=1 ∧ t r=0 ∧
      (∀ x : ℂ, x^40=1 → |f x|≤1) ∧
      ∀ x : ℂ, x^40=1 → f x=1 → t (x^2)= -t x := by
  let z := Complex.exp (2*Real.pi*Complex.I/40)
  have prim : IsPrimitiveRoot z 40 := by simpa [z] using Complex.isPrimitiveRoot_exp 40 (by decide)
  have signs : r=radical z ∨ r= -(radical z) := sq_eq_sq_iff_eq_or_eq_neg.mp (hr.trans (radical_sq prim).symm)
  obtain ⟨s,hs⟩ : ∃ s : Bool, r=(if s then radical z else -(radical z)) := by
    rcases signs with a|a
    · exact ⟨true,a⟩
    · exact ⟨false,a⟩
  let v := sharpValues (if s then 1 else -1)
  obtain ⟨f,hf⟩ := prescribe prim v
  obtain ⟨t,ht⟩ := prescribe prim traceValues
  have fe := eval_powers prim v f hf
  have te := eval_powers prim traceValues t ht
  refine ⟨f,t,?_,?_,?_,?_,?_,?_⟩
  · simpa [v,sharpValues] using hf 0
  · have er := eval_radical f v hf
    cases s <;> rw [hs] <;> norm_num [v,sharpValues] at er ⊢ <;> linarith
  · simpa [traceValues] using ht 0
  · have er := eval_radical t traceValues ht
    cases s <;> rw [hs] <;> simp_all [traceValues]
  · intro x hx
    obtain ⟨j,hj,rfl⟩ := prim.eq_pow_of_pow_eq_one hx
    rw [fe]
    exact (all_powers s ⟨j,hj⟩).1
  · intro x hx high
    obtain ⟨j,hj,rfl⟩ := prim.eq_pow_of_pow_eq_one hx
    rw [fe] at high
    rw [←pow_mul,Nat.mul_comm j,te,te]
    exact (all_powers s ⟨j,hj⟩).2 high

/-- Agreement on fortieth roots entails agreement on either square root of ten. -/
theorem agree_on_radical (r : ℂ) (hr : r^2=10) (f g : ℂ →ₗ[ℚ] ℚ)
    (h : ∀ x : ℂ, x^40=1 → f x=g x) : f r=g r := by
  let z := Complex.exp (2*Real.pi*Complex.I/40)
  have prim : IsPrimitiveRoot z 40 := by simpa [z] using Complex.isPrimitiveRoot_exp 40 (by decide)
  have powers (i : ℕ) : f (z^i)=g (z^i) := h _ (by rw [pow_right_comm,prim.pow_eq_one,one_pow])
  have eq : f (radical z)=g (radical z) := by simp only [radical,map_add,map_sub,map_neg,powers]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hr.trans (radical_sq prim).symm) with l|l
  · rwa [l]
  · rwa [l,map_neg,map_neg,neg_inj]

end CatLib.FortiethRootBound

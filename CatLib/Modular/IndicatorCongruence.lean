/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 21:28:49 +08:00
-/
module

public import CatLib.FusionCategory.Indicators.GaloisTrace
public import CatLib.NumberTheory.CyclotomicProjection
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups

/-! # Congruence invariance of primitive indicator indices

For the two primitive rows used in Ng–Schauenburg, Lemmas 6.5–6.6, a level
translation followed by a coprime rescaling suffices. The rescaling of traces
comes from the power action in the larger cyclotomic field of the rotation.
-/

@[expose] public section
namespace CatLib
open CategoryTheory IntermediateField
open scoped MatrixGroups IntermediateField

/-- The trace of a finite-order rotation at exponent `l` is unchanged
by multiplying `l` by a cyclotomic power which fixes its field of values. -/
theorem finite_order_trace_rescale {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {N M k : ℕ} [NeZero M] (dvd : N∣M) (cop : M.Coprime k) (fixes : k≡1 [MOD N])
    (T : Module.End ℂ V) (period : T^M=1) (l : ℕ) (mem : LinearMap.trace ℂ V (T^l)∈indicatorValueField ℂ N) :
    LinearMap.trace ℂ V (T^(l*k))=LinearMap.trace ℂ V (T^l) := by
  obtain ⟨σ,action⟩ := CyclotomicProjection.power_automorphism (Nat.pos_of_ne_zero (NeZero.ne M)) cop
  let ζ := Complex.exp (2*Real.pi*Complex.I/M)
  have prim : IsPrimitiveRoot ζ M := Complex.isPrimitiveRoot_exp _ (NeZero.ne M)
  rw [←galois_finite_order_trace_pow T period prim σ k l (action _ prim.pow_eq_one)]
  have equal : σ.toAlgHom.comp (indicatorValueField ℂ N).val = (indicatorValueField ℂ N).val := by
    apply IntermediateField.adjoin_algHom_ext ℚ
    intro x hx
    change x^N=1 at hx
    change σ x=x
    have full : x^M=1 := by obtain ⟨q,rfl⟩ := dvd; rw [pow_mul,hx,one_pow]
    exact (action _ full).trans
      ((pow_eq_pow_of_modEq fixes hx).trans (pow_one x))
  exact DFunLike.congr_fun equal ⟨_,mem⟩

/-- The two primitive coordinate vectors are invariant modulo a principal
congruence subgroup for any indicator family satisfying rotation, translation
and coprime rescaling. This is the primitive-pair step of Lemma 6.4. -/
theorem indicator_rows_of_congruence {A : Type*} {N : ℕ} (F : ℤ → ℤ → A)
    (rotate : ∀ {a b c d}, F a b=F c d → F b (-a)=F d (-c))
    (translate : ∀ l : ℤ, F 1 0=F 1 (N*l))
    (rescale : ∀ a k : ℤ, IsCoprime a k → k≡1 [ZMOD (N:ℤ)] → F a 1=F a k)
    (γ : SL(2,ℤ)) (level : γ∈CongruenceSubgroup.Gamma N) :
    F 1 0=F (γ 0 0) (γ 0 1) ∧ F 0 1=F (γ 1 0) (γ 1 1) := by
  obtain ⟨aa,ab,ba,bb⟩ := CongruenceSubgroup.Gamma_mem.mp level
  have one {k : ℤ} (h : (k:ZMod N)=1) : k≡1 [ZMOD (N:ℤ)] :=
    (ZMod.intCast_eq_intCast_iff _ _ N).mp (by simpa using h)
  have move {l : ℤ} (h : (l:ZMod N)=0) : F 1 0=F 1 l := by
    obtain ⟨t,ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd l N).mp h
    rw [ht]; exact translate t
  have det := γ.property
  rw [Matrix.det_fin_two] at det
  change γ 0 0*γ 1 1-γ 0 1*γ 1 0=1 at det
  have fst : IsCoprime (-(γ 0 1)) (γ 0 0) := ⟨γ 1 0,γ 1 1,by linear_combination det⟩
  have snd : IsCoprime (γ 1 0) (γ 1 1) := ⟨-(γ 0 1),γ 0 0,by linear_combination det⟩
  have first := rotate (rescale _ _ fst (one aa))
  refine ⟨(move ab).trans (by simpa using first),?_⟩
  have shift := rotate (rotate (rotate (move (l:= -(γ 1 0)) (by simp [ba]))))
  exact (by simpa using shift : F 0 1=F (γ 1 0) 1).trans (rescale _ _ snd (one bb))

end CatLib

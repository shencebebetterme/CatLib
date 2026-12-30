/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 23:12:46 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SphereDetection
public import Mathlib.Algebra.BigOperators.Ring.Multiset

/-! # The endomorphism system in the rigidity comparison

The trace form is perfect and invariant. Its Frobenius roots are the
pairwise ratios of the roots on the original system. In particular a
pure point test is still pure on endomorphisms.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Module LinearMap Representation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

variable {A V : Type} [Group A]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {ρ τ : Representation ℂ A V} {a : A}

def traceFunctional : End ℂ V →ₗ[ℂ] Module.Dual ℂ (End ℂ V) :=
  LinearMap.mk₂ ℂ (fun x y => trace ℂ V (x * y))
    (by intros; rw [add_mul,map_add]) (by intros; rw [smul_mul_assoc,map_smul])
    (by intros; rw [mul_add,map_add]) (by intros; rw [mul_smul_comm,map_smul])

theorem traceFunction_injective : Function.Injective (traceFunctional (V := V)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x h
  apply LinearMap.ext
  intro v
  change x v = 0
  by_contra ne
  obtain ⟨f,hf⟩ := Projective.exists_dual_eq_one ℂ ne
  have e : trace ℂ V (x * f.smulRight v) = 0 := DFunLike.congr_fun h _
  have u : x * f.smulRight v = f.smulRight (x v) := by
    apply LinearMap.ext
    intro y
    exact map_smul x (f y) v
  rw [u,trace_smulRight,hf] at e
  exact one_ne_zero e

def traceForm (ρ : Representation ℂ A V) : InvariantForm (ρ.linHom ρ) where
  form := LinearEquiv.ofInjectiveOfFinrankEq traceFunctional traceFunction_injective
    Subspace.dual_finrank_eq.symm
  invariant a u v := by
    change trace ℂ V (ρ a * (u * ρ a⁻¹) * (ρ a * (v * ρ a⁻¹))) = trace ℂ V (u * v)
    rw [mul_assoc,mul_assoc u,← mul_assoc (ρ a⁻¹),← map_mul,inv_mul_cancel,map_one,one_mul,
      ← mul_assoc u,trace_mul_comm, mul_assoc,← map_mul,inv_mul_cancel,map_one,mul_one]

theorem PureAt.inv (h : PureAt ρ a) : PureAt ρ a⁻¹ := by
  intro z hz
  have e := (End.hasEigenvalue_iff_isRoot_charpoly _ _).mpr
    ((Polynomial.mem_roots (ρ a⁻¹).charpoly_monic.ne_zero).mp hz)
  obtain ⟨l,hl,t⟩ := eigenvalue_inverse (ρ := ρ) (a := a) e
  have k := h l ((Polynomial.mem_roots (ρ a).charpoly_monic.ne_zero).mpr
    ((End.hasEigenvalue_iff_isRoot_charpoly _ _).mp hl))
  simpa only [norm_mul,k,mul_one,norm_one] using congrArg Norm.norm t

private theorem products (u v : Multiset ℂ) (n : ℕ) :
    ((u.bind fun a => v.map fun b => a * b).map (· ^ n)).sum =
      (u.map (· ^ n)).sum * (v.map (· ^ n)).sum := by
  induction u using Multiset.induction_on with
  | empty => simp
  | cons x u ih =>
    simp only [Multiset.cons_bind,Multiset.map_add,Multiset.sum_add,Multiset.map_map,
      Function.comp_def,mul_pow,Multiset.map_cons,Multiset.sum_cons,add_mul,ih]
    rw [Multiset.sum_map_mul_left]

theorem adjoint_roots (ρ : Representation ℂ A V) (a : A) :
    (ρ.linHom ρ a).charpoly.roots =
      (ρ a).charpoly.roots.bind (fun x => (ρ a⁻¹).charpoly.roots.map fun y => x*y) := by
  apply multiset_of_powers (zero_not_root ((Group.isUnit a).map (ρ.linHom ρ)))
  · intro h
    obtain ⟨x,hx,m⟩ := Multiset.mem_bind.mp h
    obtain ⟨y,hy,k⟩ := Multiset.mem_map.mp m
    exact (mul_ne_zero (fun e => zero_not_root ((Group.isUnit a).map ρ) (e ▸ hx))
      (fun e => zero_not_root ((Group.isUnit a⁻¹).map ρ) (e ▸ hy))) k
  intro n _
  rw [products,← power_trace_roots,← power_trace_roots,← power_trace_roots,
    ← map_pow,← map_pow,← map_pow,inv_pow]
  exact adjoint_character ρ _

theorem PureAt.adjoint (h : PureAt ρ a) : PureAt (ρ.linHom ρ) a := by
  intro z hz
  rw [adjoint_roots] at hz
  obtain ⟨x,hx,m⟩ := Multiset.mem_bind.mp hz
  obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp m
  rw [norm_mul,h _ hx,h.inv _ hy,one_mul]

theorem adjoint_match (h : (ρ a).charpoly = (τ a).charpoly) :
    (ρ.linHom ρ a).charpoly = (τ.linHom τ a).charpoly := by
  apply charpoly_of_roots
  rw [adjoint_roots,adjoint_roots,h,inverse_of_charpoly h]

end CatLib.Frobenius.External.Companion

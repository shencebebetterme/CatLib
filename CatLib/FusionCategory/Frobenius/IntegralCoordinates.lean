/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 20:38:50 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.IntegralSandwich
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Integral coordinates for a stable spanning group

A cyclic vector in the image of the minimal operator has integral
matrix coefficients against a nonzero linear form. Its translates
span by irreducibility, and translates of the form span the dual.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Constituent
open Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ G V}

theorem irreducible_orbit_span (irr : ρ.IsIrreducible) {x : V} (ne : x ≠ 0) :
    Submodule.span ℂ (Set.range fun g => ρ g x) = ⊤ := by
  let P : Subrepresentation ρ := {
    toSubmodule := Submodule.span ℂ (Set.range fun g => ρ g x)
    apply_mem_toSubmodule := by
      intro g
      change Submodule.span ℂ (Set.range fun g => ρ g x) ≤
        (Submodule.span ℂ (Set.range fun g => ρ g x)).comap (ρ g)
      apply Submodule.span_le.mpr
      rintro _ ⟨k,rfl⟩
      exact Submodule.subset_span ⟨g*k,by simp only [map_mul,End.mul_apply]⟩ }
  have hx : x ∈ P := Submodule.subset_span ⟨1,by simp only [map_one,End.one_apply]⟩
  rcases eq_bot_or_eq_top P with h|h
  · rw [h] at hx
    exact (ne hx).elim
  · change P.toSubmodule = ⊤
    rw [h]; rfl

variable [FiniteDimensional ℂ V]

private theorem dual_coordinates (irr : ρ.IsIrreducible) (f : Module.Dual ℂ V) (ne : f ≠ 0) :
    ∃ (ι : Type) (_ : Finite ι) (e : V ≃ₗ[ℂ] (ι → ℂ)) (a : ι → G),
      ∀ v i, e v i = f (ρ (a i) v) := by
  let F (g : G) := f.comp (ρ g)
  have full : Submodule.span ℂ (Set.range F) = ⊤ := by
    apply Submodule.span_eq_top_of_ne_zero
    intro x hx
    by_contra! h
    have le : Submodule.span ℂ (Set.range fun g => ρ g x) ≤ LinearMap.ker f := by
      apply Submodule.span_le.mpr
      rintro _ ⟨g,rfl⟩
      exact h (F g) (Set.mem_range_self g)
    rw [irreducible_orbit_span irr hx] at le
    exact ne (LinearMap.ker_eq_top.mp (top_unique le))
  obtain ⟨ι,a,_,eq,li⟩ := exists_linearIndependent' ℂ F
  let b := Basis.mk li (eq.trans full).ge
  refine ⟨ι,Module.Finite.finite_basis b,
    (Module.evalEquiv ℂ V).trans (b.constr ℂ).symm,a,fun v i => ?_⟩
  rw [LinearEquiv.trans_apply,Basis.constr_symm_apply,Basis.coe_mk]
  rfl

theorem StableSpan.integral_coordinates (h : StableSpan ρ) (irr : ρ.IsIrreducible) :
    ∃ (ι : Type) (_ : Finite ι) (e : V ≃ₗ[ℂ] (ι → ℂ)) (L : Submodule ℤ V),
      L.FG ∧ Submodule.span ℂ (L : Set V) = ⊤ ∧
      (∀ g v, v ∈ L → ρ g v ∈ L) ∧ ∀ v ∈ L, ∀ i, IsIntegral ℤ (e v i) := by
  have : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) ρ.asModule
  obtain ⟨M,T,ne,fg,full,stable,t,integ⟩ := integral_sandwich h
  obtain ⟨v,hv,nz⟩ : ∃ v ∈ M, T v ≠ 0 := by
    by_contra! h0
    have le : Submodule.span ℂ (M : Set V) ≤ LinearMap.ker T := Submodule.span_le.mpr h0
    rw [full] at le
    exact ne (LinearMap.ker_eq_top.mp (top_unique le))
  obtain ⟨p,hp⟩ := Projective.exists_dual_eq_one ℂ nz
  have nf : p.comp T ≠ 0 := by
    intro hz
    exact zero_ne_one ((congrArg (fun f : Module.Dual ℂ V => f v) hz).symm.trans hp)
  obtain ⟨ι,fi,e,a,he⟩ := dual_coordinates irr (p.comp T) nf
  let s := Set.range fun g => ρ g (T v)
  let L := Submodule.span ℤ s
  have le : L ≤ M := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    exact stable g _ (t v hv)
  refine ⟨ι,fi,e,L,fg.of_le le,top_unique ((irreducible_orbit_span irr nz).ge.trans
    (Submodule.span_mono (Submodule.subset_span (R := ℤ)))),?_,?_⟩
  · intro g
    change L ≤ L.comap ((ρ g).restrictScalars ℤ)
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    exact Submodule.subset_span ⟨g*k,by simp only [map_mul,End.mul_apply,LinearMap.restrictScalars_apply]⟩
  · intro z hz i
    let q := ((LinearMap.proj i).comp e.toLinearMap).restrictScalars ℤ
    have le : L ≤ (integralClosure ℤ ℂ).toSubmodule.comap q := by
      apply Submodule.span_le.mpr
      rintro _ ⟨k,rfl⟩
      change IsIntegral ℤ (e (ρ k (T v)) i)
      obtain ⟨x,hx,hx'⟩ := integ (a i * k)
      simp only [map_mul,End.mul_apply] at hx'
      rw [he,LinearMap.comp_apply,hx',map_smul,hp,smul_eq_mul,mul_one]
      exact hx
    exact le hz

end CatLib.Frobenius.Constituent

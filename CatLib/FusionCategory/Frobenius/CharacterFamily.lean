/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 17:54:44 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CharacterTangent
public import CatLib.FusionCategory.Frobenius.IrreducibleFamily
public import CatLib.FusionCategory.Frobenius.CharacterDerivations
public import Mathlib.GroupTheory.Finiteness

/-! # Coordinate functions on families of representations

Finite generation of the group gives finite type of the coordinate algebra.
Relations may be infinite in number. They hold identically as equations of
functions, so every derivation automatically differentiates all of them.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.CharacterFamily

open Module
variable {G V ι J : Type} [Group G] [AddCommGroup V] [Module ℂ V]
  [Fintype ι] [DecidableEq ι]
variable (b : Basis ι ℂ V) (ρ : J → Representation ℂ G V)

/-- A common finite type coordinate algebra for all matrix entries. -/
theorem coordinates [Group.FG G] :
    ∃ A : Subalgebra ℂ (J → ℂ), A.FG ∧
      ∀ g i j, (fun t => LinearMap.toMatrix b b (ρ t g) i j) ∈ A := by
  classical
  obtain ⟨S,gen,fin⟩ := Monoid.fg_iff.mp (Group.fg_iff_monoid_fg.mp (inferInstance : Group.FG G))
  have := fin.to_subtype
  let f (g : G) (i j : ι) (t : J) := LinearMap.toMatrix b b (ρ t g) i j
  let U := Set.range (fun p : S × ι × ι => f p.1.val p.2.1 p.2.2)
  let A := Algebra.adjoin ℂ U
  have hu : U.Finite := Set.finite_range _
  refine ⟨A,⟨hu.toFinset,by rw [Set.Finite.coe_toFinset]⟩,?_⟩
  change ∀ g i j, f g i j ∈ A
  intro g
  have hg : g ∈ Submonoid.closure S := by rw [gen]; trivial
  induction hg using Submonoid.closure_induction with
  | mem g hg =>
    exact fun i j => Algebra.subset_adjoin (s := U) ⟨(⟨g,hg⟩,i,j),rfl⟩
  | one =>
    intro i j
    have e : f 1 i j = algebraMap ℂ (J → ℂ) ((1 : Matrix ι ι ℂ) i j) := by
      funext t
      unfold f
      rw [map_one,LinearMap.toMatrix_one]
      rfl
    rw [e]
    exact A.algebraMap_mem _
  | mul g h _ _ ih ik =>
    intro i j
    have e : f (g*h) i j = ∑ u, f g i u * f h u j := by
      funext t
      simp only [f,map_mul,LinearMap.toMatrix_mul,Matrix.mul_apply,Finset.sum_apply,Pi.mul_apply]
    rw [e]
    exact A.sum_mem fun u _ => A.mul_mem (ih i u) (ik u j)

variable {b ρ} {A : Subalgebra ℂ (J → ℂ)}
  (hm : ∀ g i j, (fun t => LinearMap.toMatrix b b (ρ t g) i j) ∈ A)

def entry (g : G) (i j : ι) : A := ⟨_,hm g i j⟩

@[simp] theorem entry_apply (g : G) (i j : ι) (t : J) :
    (entry hm g i j).val t = LinearMap.toMatrix b b (ρ t g) i j := rfl

theorem entry_mul (g h : G) (i j : ι) :
    entry hm (g*h) i j = ∑ u, entry hm g i u * entry hm h u j := by
  apply Subtype.ext
  funext t
  simp [Finset.sum_apply,LinearMap.toMatrix_mul,Matrix.mul_apply]

def trace (g : G) : A := ∑ i, entry hm g i i

theorem trace_apply (g : G) (t : J) :
    (trace hm g).val t = LinearMap.trace ℂ V (ρ t g) := by
  rw [LinearMap.trace_eq_matrix_trace ℂ b,Matrix.trace]
  simp [trace,Finset.sum_apply]

variable (d : Derivation ℤ A A) (t : J)

def changeAt (g : G) : Matrix ι ι ℂ :=
  Matrix.of fun i j => (d (entry hm g i j)).val t

theorem change_mul (g h : G) :
    changeAt hm d t (g*h) =
      changeAt hm d t g * LinearMap.toMatrix b b (ρ t h) +
      LinearMap.toMatrix b b (ρ t g) * changeAt hm d t h := by
  ext i j
  simp only [changeAt, Matrix.of_apply,entry_mul,map_sum,Derivation.leibniz,smul_eq_mul,
    AddSubmonoidClass.coe_finsetSum,Finset.sum_apply,Subalgebra.coe_add,Subalgebra.coe_mul,Pi.add_apply,
    Pi.mul_apply,entry_apply,Matrix.add_apply,Matrix.mul_apply,Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

def variation : Variation (ρ t) where
  δ g := (LinearMap.toMatrix b b).symm (changeAt hm d t g)
  mul g h := by
    apply (LinearMap.toMatrix b b).injective
    rw [map_add,LinearMap.toMatrix_mul,LinearMap.toMatrix_mul,
      LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,
      change_mul]

theorem variation_trace (g : G) :
    LinearMap.trace ℂ V ((variation hm d t).δ g) = (d (trace hm g)).val t := by
  rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
  simp [variation,trace,changeAt,Finset.sum_apply]

theorem variation_vanish (g : G) (hg : ∀ i, ρ i g = 1) : (variation hm d t).δ g = 0 := by
  have e : changeAt hm d t g = 0 := by
    ext i j
    have h : entry hm g i j = if i = j then 1 else 0 := by
      apply Subtype.ext
      funext u
      rw [entry_apply,hg,LinearMap.toMatrix_one,Matrix.one_apply]
      split <;> rfl
    simp only [changeAt,Matrix.of_apply,h,Matrix.zero_apply]
    split <;> simp
  change (LinearMap.toMatrix b b).symm _ = 0
  rw [e,map_zero]

end CatLib.Frobenius.External.CharacterFamily

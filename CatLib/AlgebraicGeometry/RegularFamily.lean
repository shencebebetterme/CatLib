/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 11:57:29 +08:00
-/
module

public import CatLib.AlgebraicGeometry.DualPoints
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.Algebra.Algebra.Pi
import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Differentiating vector-valued regular functions

A family is regular with a prescribed differential if every linear coordinate
is represented by an element of the coordinate ring with those first variations.
This formulation also works for infinite-dimensional target spaces, as occur
when imposing identities on all objects of a category.
-/

@[expose] public section
noncomputable section

namespace CatLib.Affine

open TrivSqZeroExt

variable {k B X T : Type*} [Field k] [CommRing B] [Algebra k B]

/-- A separating family of points, a base point, and specified tangent vectors there. -/
structure Parameters (k B X T : Type*) [Field k] [CommRing B] [Algebra k B] where
  eval : X → B →ₐ[k] k
  separates : ∀ b c, (∀ x, eval x b = eval x c) → b = c
  base : X
  tangent : T → B →ₐ[k] DualNumber k
  residue : ∀ t, (residueDual k).comp (tangent t) = eval base

/-- Geometric points separate elements of an integral finite type algebra. -/
theorem points_separate [IsAlgClosed k] [Algebra.FiniteType k B] [IsDomain B]
    (a b : B) (h : ∀ p : B →ₐ[k] k, p a = p b) : a = b := by
  have hj : IsJacobsonRing B := isJacobsonRing_of_finiteType (A := k)
  obtain ⟨M, hM, eM⟩ := isJacobsonRing_iff_sInf_maximal.mp hj (Ideal.isPrime_bot (α := B))
  suffices a - b ∈ (⊥ : Ideal B) from sub_eq_zero.mp this
  rw [eM, Ideal.mem_sInf]
  intro J hJ
  rcases hM J hJ with hmax | rfl
  · let := Ideal.Quotient.field J
    have := finite_of_finite_type_of_isJacobsonRing k (B ⧸ J)
    let l : B ⧸ J →ₐ[k] k := IsAlgClosed.lift
    rw [← Ideal.Quotient.eq]
    exact l.injective (h (l.comp (Ideal.Quotient.mkₐ k J)))
  · exact Submodule.mem_top

namespace Parameters

variable {V W U : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    [AddCommGroup U] [Module k U] (P : Parameters k B X T)

/-- `v` has regular coordinates on `X` and variation `dv` on the specified tangents. -/
def Regular (v : X → V) (dv : T → V) : Prop :=
  ∀ l : V →ₗ[k] k, ∃ b : B, (∀ x, P.eval x b = l (v x)) ∧
    ∀ t, (P.tangent t b).snd = l (dv t)

variable {P} {v : X → V} {dv : T → V} {w : X → W} {dw : T → W}

/-- The chain rule for a linear map. -/
theorem Regular.linear (h : P.Regular v dv) (L : V →ₗ[k] W) :
    P.Regular (fun x => L (v x)) (fun t => L (dv t)) :=
  fun l => h (l.comp L)

theorem Regular.ext_derivative (h : P.Regular v dv) {du : T → V} (g : P.Regular v du) :
    dv = du := by
  funext t
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff k _).mp
  intro l
  obtain ⟨a, ha, ha'⟩ := h l
  obtain ⟨b, hb, hb'⟩ := g l
  obtain rfl := P.separates a b fun x => (ha x).trans (hb x).symm
  rw [map_sub, ← ha', ← hb', sub_self]

theorem Regular.zero_derivative (h : P.Regular v dv) (hz : ∀ x, v x = 0) (t : T) : dv t = 0 := by
  have h0 : P.Regular v (fun _ => 0) := fun l => ⟨0, by simp [hz], by simp⟩
  exact congrFun (h.ext_derivative h0) t

/-- A bilinear operation differentiates by the product rule. Only the first
input space needs a finite basis. -/
theorem Regular.bilinear [FiniteDimensional k V] (h : P.Regular v dv) (g : P.Regular w dw)
    (L : V →ₗ[k] W →ₗ[k] U) :
    P.Regular (fun x => L (v x) (w x))
      (fun t => L (dv t) (w P.base) + L (v P.base) (dw t)) := by
  classical
  intro l
  let b := Module.finBasis k V
  choose a ha ha' using fun i => h (b.coord i)
  choose c hc hc' using fun i => g (l.comp (L (b i)))
  have sum (z : V) (y : W) : ∑ i, b.coord i z * l (L (b i) y) = l (L z y) := by
    conv_rhs => rw [← b.sum_repr z]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Module.Basis.coord_apply]
  refine ⟨∑ i, a i * c i, ?_, ?_⟩
  · intro x
    rw [map_sum]
    simp only [map_mul, ha, hc, LinearMap.comp_apply]
    exact sum _ _
  · intro t
    have fst (z : B) : (P.tangent t z).fst = P.eval P.base z :=
      DFunLike.congr_fun (P.residue t) z
    rw [map_sum, map_add, ← sum (dv t), ← sum (v P.base), ← Finset.sum_add_distrib]
    change (sndHom k k) (∑ i, P.tangent t (a i * c i)) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (P.tangent t (a i * c i)).snd = _
    rw [map_mul, snd_mul, fst, fst, ha, ha', hc, hc']
    simp [add_comm]

end Parameters
end CatLib.Affine

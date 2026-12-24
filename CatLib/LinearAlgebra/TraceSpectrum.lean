/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 20:18:28 +08:00
-/
module

public import CatLib.LinearAlgebra.TraceDensity
public import Mathlib.Analysis.InnerProductSpace.Spectrum

/-! # Spectral projections in a finite-dimensional tracial star algebra

Diagonalize left multiplication for the trace inner product. The
components of the unit are orthogonal projections in the algebra
itself. This argument makes no choice of simple matrix blocks.
-/

@[expose] public section
noncomputable section
namespace CatLib
open Module Module.End Finset
open scoped Classical ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]

structure SpectralResolution (x : A) where
  Index : Type
  [finite : Fintype Index]
  value : Index → ℝ
  proj : Index → A
  nonzero : ∀ i, proj i ≠ 0
  projection : ∀ i, IsStarProjection (proj i)
  orthogonal : ∀ ⦃i j⦄, i ≠ j → proj i * proj j = 0
  complete : ∑ i, proj i = 1
  eigen : ∀ i, x * proj i = (value i : ℂ) • proj i
  separated : Function.Injective value

attribute [instance] SpectralResolution.finite

namespace IsPositiveTrace
variable {t : A →ₗ[ℂ] ℂ} (ht : IsPositiveTrace t)

theorem orthogonal_eigenvectors {x a b : A} (hx : star x = x) {r s : ℂ}
    (ha : x*a = r • a) (hb : x*b = s • b) (hr : star r = r) (ne : r ≠ s) :
    star a * b = 0 := by
  by_contra h
  apply ne
  apply smul_left_injective ℂ h
  dsimp only
  conv_rhs => rw [← mul_smul_comm,← hb,← mul_assoc,← hx,← star_mul,ha,star_smul,hr,smul_mul_assoc]

include ht
variable [FiniteDimensional ℂ A]

theorem exists_spectralResolution {x : A} (hx : star x = x) :
    Nonempty (SpectralResolution x) := by
  let core := ht.traceInner (LinearMap.id : A →ₗ[ℂ] A) Function.injective_id
  let : NormedAddCommGroup A := core.toNormedAddCommGroup
  let : InnerProductSpace ℂ A := InnerProductSpace.ofCore core.toCore
  let T := LinearMap.mulLeft ℂ x
  have hT : T.IsSymmetric := by
    intro a b
    change t (star (x*a)*b) = t (star a*(x*b))
    rw [star_mul,hx,mul_assoc]
  let J := Eigenvalues T
  let e : J → A := fun i => (hT.diagonalization 1 i).val
  have mul (i : J) : x * e i = i.val • e i :=
    mem_eigenspace_iff.mp (hT.diagonalization 1 i).property
  have sa (i : J) : star i.val = i.val := hT.conj_eigenvalue_eq_self i.property
  have ortho {i j : J} (hne : i ≠ j) : star (e i) * e j = 0 :=
    orthogonal_eigenvectors hx (mul i) (mul j) (sa i) (fun h => hne (Subtype.ext h))
  have total : ∑ i, e i = 1 := (hT.diagonalization_symm_apply
    (hT.diagonalization 1)).symm.trans (hT.diagonalization.symm_apply_apply 1)
  have adj (i : J) : star (e i) = e i := by
    have l : star (e i) * e i = star (e i) := by
      calc
        _ = star (e i) * ∑ j, e j := by
          rw [mul_sum,Fintype.sum_eq_single i]
          exact fun j h => ortho h.symm
        _ = _ := by rw [total,mul_one]
    have r := congrArg star l
    rw [star_mul,star_star] at r
    exact l.symm.trans r
  refine ⟨⟨J,fun i => i.val.re,e,?_,?_,?_,total,?_,?_⟩⟩
  · intro i h
    obtain ⟨v,hv,nv⟩ := HasEigenvalue.exists_hasEigenvector (show HasEigenvalue T i.val from i.property)
    have k : x * v = i.val • v := mem_eigenspace_iff.mp hv
    apply nv
    rw [← one_mul v,← total,sum_mul]
    refine sum_eq_zero fun j _ => ?_
    by_cases a : j = i
    · rw [a,h,zero_mul]
    rw [← adj j]
    exact orthogonal_eigenvectors hx (mul j) k (sa j) (fun t => a (Subtype.ext t))
  · intro i
    refine ⟨?_,adj i⟩
    change e i * e i = e i
    calc
      _ = e i * ∑ j, e j := by
        rw [mul_sum,Fintype.sum_eq_single i]
        exact fun j h => by rw [← adj i,ortho h.symm]
      _ = _ := by rw [total,mul_one]
  · intro i j h
    rw [← adj i,ortho h]
  · intro i
    rw [Complex.conj_eq_iff_re.mp (sa i),mul]
  · intro i j h
    exact Subtype.ext ((Complex.conj_eq_iff_re.mp (sa i)).symm.trans
      ((congrArg Complex.ofReal h).trans (Complex.conj_eq_iff_re.mp (sa j))))

def spectralResolution (ht : IsPositiveTrace t) {x : A} (hx : star x = x) : SpectralResolution x :=
  (ht.exists_spectralResolution hx).some

omit ht [FiniteDimensional ℂ A] in
theorem positive_projection (ht : IsPositiveTrace t) {e : A} (he : IsStarProjection e) (hn : e ≠ 0) :
    0 < t e := by
  obtain ⟨r,p,h⟩ := ht.2.2 e hn
  rw [show star e = e from he.isSelfAdjoint,he.isIdempotentElem.eq] at h
  rw [h]
  exact Complex.zero_lt_real.mpr p

omit [FiniteDimensional ℂ A] in
theorem value_nonneg {x : A} (D : SpectralResolution (star x * x)) (i : D.Index) :
    0 ≤ D.value i := by
  have h := ht.square_nonneg (x * D.proj i)
  have p := D.projection i
  rw [star_mul,mul_assoc,← mul_assoc (star x),D.eigen,
    show star (D.proj i) = _ from p.isSelfAdjoint,mul_smul_comm,p.isIdempotentElem.eq,
    map_smul,smul_eq_mul] at h
  have a := (Complex.nonneg_iff.mp h).1
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at a
  exact nonneg_of_mul_nonneg_left a (Complex.pos_iff.mp (ht.positive_projection p (D.nonzero _))).1

end IsPositiveTrace
end CatLib

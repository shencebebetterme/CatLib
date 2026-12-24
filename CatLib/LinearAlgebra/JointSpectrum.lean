/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 21:02:00 +08:00
-/
module

public import CatLib.LinearAlgebra.TraceSpectrum

/-! # Joint spectral projections

The projections of a self-adjoint element commute with every element
in its commutant. Two commuting self-adjoint elements therefore have
a common family of orthogonal spectral projections.
-/

@[expose] public section
noncomputable section
namespace CatLib
open Finset
open scoped Classical ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A]

/-- An orthogonal resolution of the identity, allowing empty intersections. -/
structure ProjectionFamily (I : Type*) [Fintype I] (A : Type*) [Ring A] [StarRing A] where
  proj : I → A
  projection : ∀ i, IsStarProjection (proj i)
  orthogonal : ∀ ⦃i j⦄, i ≠ j → proj i * proj j = 0
  complete : ∑ i, proj i = 1

namespace SpectralResolution
variable {x y : A} (D : SpectralResolution x) (E : SpectralResolution y)

def family : ProjectionFamily D.Index A :=
  ⟨D.proj,D.projection,D.orthogonal,D.complete⟩

theorem spectral_sum : x = ∑ i, (D.value i : ℂ) • D.proj i := by
  conv_lhs => rw [← mul_one x,← D.complete,mul_sum]
  exact sum_congr rfl (fun i _ => D.eigen i)

theorem right_eigen (i : D.Index) : D.proj i * x = (D.value i : ℂ) • D.proj i := by
  conv_lhs => rhs; rw [D.spectral_sum]
  rw [mul_sum,Fintype.sum_eq_single i,mul_smul_comm,(D.projection i).isIdempotentElem.eq]
  exact fun j h => by rw [mul_smul_comm,D.orthogonal h.symm,smul_zero]

theorem off_diagonal (h : Commute x y) {i j : D.Index} (n : i ≠ j) :
    D.proj i * y * D.proj j = 0 := by
  by_contra e
  apply n
  apply D.separated
  apply Complex.ofReal_injective
  apply smul_left_injective ℂ e
  dsimp only
  rw [← smul_mul_assoc,← smul_mul_assoc,← D.right_eigen,mul_assoc _ x,h.eq,
    ← mul_assoc,mul_assoc _ x,D.eigen,mul_smul_comm]

theorem commute (h : Commute x y) (i : D.Index) : Commute (D.proj i) y := by
  calc
    D.proj i * y = D.proj i * y * D.proj i := by
      conv_lhs => rw [← mul_one (D.proj i * y),← D.complete,mul_sum]
      exact Fintype.sum_eq_single i fun j n => D.off_diagonal h n.symm
    _ = y * D.proj i := by
      conv_rhs => rw [← one_mul (y * D.proj i),← D.complete,sum_mul]
      rw [mul_assoc]
      symm
      exact Fintype.sum_eq_single i fun j n => by rw [← mul_assoc,D.off_diagonal h n]

theorem joint_commute (h : Commute x y) (i : D.Index) (j : E.Index) :
    Commute (D.proj i) (E.proj j) := (E.commute (D.commute h i).symm j).symm

def joint (h : Commute x y) : ProjectionFamily (D.Index × E.Index) A where
  proj ij := D.proj ij.1 * E.proj ij.2
  projection ij := (D.projection _).mul (E.projection _) (D.joint_commute E h _ _)
  orthogonal := by
    rintro ⟨i,j⟩ ⟨k,l⟩ n
    dsimp only
    rw [mul_assoc,← mul_assoc (E.proj j),(D.joint_commute E h k j).symm.eq,
      mul_assoc,← mul_assoc]
    by_cases a : i = k
    · rw [E.orthogonal (show j ≠ l from fun e => n (Prod.ext a e)),mul_zero]
    rw [D.orthogonal a,zero_mul]
  complete := by
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum,E.complete,mul_one,D.complete]

theorem joint_expand (h : Commute x y) (a b : ℂ) :
    a • x + b • y =
      ∑ ij, (a * D.value ij.1 + b * E.value ij.2) • (D.joint E h).proj ij := by
  simp only [joint,add_smul,← smul_smul,sum_add_distrib,← smul_sum]
  congr 2
  · rw [Fintype.sum_prod_type]
    simp only [← smul_sum,← mul_sum,E.complete,mul_one,← D.spectral_sum]
  rw [Fintype.sum_prod_type,sum_comm]
  simp only [← smul_sum,← sum_mul,D.complete,one_mul,← E.spectral_sum]

end SpectralResolution
end CatLib

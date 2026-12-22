/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 05:53:40 +08:00
-/
module

public import Mathlib.Algebra.Star.StarAlgHom
public import Mathlib.Algebra.Star.BigOperators
public import Mathlib.Analysis.Complex.Basic

/-! # Trace-preserving inclusions with a finite Pimsner–Popa basis -/

@[expose] public section
noncomputable section
namespace CatLib.Subfactor
open scoped Classical
set_option backward.isDefEq.respectTransparency false

/-- The algebraic data of a tracial inclusion. Neither completeness
nor an analytic topology is needed for the finite frame calculation. -/
structure Inclusion (N M : Type) [Ring N] [Ring M] [StarRing N] [StarRing M]
    [Algebra ℂ N] [Algebra ℂ M] where
  ι : N →⋆ₐ[ℂ] M
  E : M →ₗ[ℂ] N
  expect_one : E 1 = 1
  left (a : N) (x : M) : E (ι a * x) = a * E x
  right (x : M) (a : N) : E (x * ι a) = E x * a
  adjoint (x : M) : E (star x) = star (E x)
  tr : N →ₗ[ℂ] ℂ
  tr_adjoint (a : N) : tr (star a) = star (tr a)
  normalized : tr 1 = 1
  cyclic (x y : M) : tr (E (x * y)) = tr (E (y * x))
  positive (a : N) : 0 ≤ (tr (a * star a)).re
  faithful (a : N) : (tr (a * star a)).re = 0 → a = 0
  factor (z : M) : (∀ x, x * z = z * x) → ∃ c : ℂ, z = c • (1 : M)
  base_factor (z : N) : (∀ a, a * z = z * a) → ∃ c : ℂ, z = c • (1 : N)

variable {N M : Type} [Ring N] [Ring M] [StarRing N] [StarRing M]
  [Algebra ℂ N] [Algebra ℂ M]

variable (P : Inclusion N M)

@[simp] theorem Inclusion.expect (a : N) : P.E (P.ι a) = a := by
  simpa [P.expect_one] using P.left a 1

theorem Inclusion.trace_mul (a b : N) : P.tr (a * b) = P.tr (b * a) := by
  simpa [P.left] using P.cyclic (P.ι a) (P.ι b)

/-- Left basis convention. The spanning equation allows redundant
frames, including a final generator supported on a proper projection. -/
structure Basis where
  size : ℕ
  b : Fin size → M
  expand (x : M) : ∑ i, P.ι (P.E (x * star (b i))) * b i = x

namespace Basis
variable {P} (B : Basis P)

theorem expand_star (x : M) : ∑ i, star (B.b i) * P.ι (P.E (B.b i * x)) = x := by
  simpa [star_sum,← map_star,← P.adjoint] using congrArg star (B.expand (star x))

/-- The frame element is independent of the basis. -/
def element : M := ∑ i, star (B.b i) * B.b i

theorem balanced (D : Basis P) (x : M) : x * B.element = D.element * x := by
  simp only [element,Finset.mul_sum,Finset.sum_mul]
  calc
    _ = ∑ i, (∑ j, star (D.b j) * P.ι (P.E (D.b j * (x * star (B.b i))))) * B.b i := by
      simp only [D.expand_star,mul_assoc]
    _ = ∑ j, star (D.b j) * ∑ i, P.ι (P.E (D.b j * x * star (B.b i))) * B.b i := by
      simp only [Finset.sum_mul,Finset.mul_sum,mul_assoc]
      exact Finset.sum_comm
    _ = _ := by simp_rw [B.expand,mul_assoc]

theorem element_eq (D : Basis P) : B.element = D.element := by simpa using B.balanced D 1

/-- Murray–von Neumann dimension of the left module, evaluated on
the Gram projection of the basis. -/
def index : ℝ := ∑ i, (P.tr (P.E (B.b i * star (B.b i)))).re

theorem trace_element : (P.tr (P.E B.element)).re = B.index := by
  simp only [element,index,map_sum,Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ => congrArg Complex.re (P.cyclic _ _)

theorem index_eq (D : Basis P) : B.index = D.index := by
  rw [← B.trace_element,← D.trace_element,B.element_eq D]

theorem scalar : B.element = P.tr (P.E B.element) • (1 : M) := by
  obtain ⟨c,h⟩ := P.factor B.element (B.balanced B)
  rw [h,map_smul,P.expect_one,map_smul,P.normalized,smul_eq_mul,mul_one]

theorem element_index : B.element = (B.index : ℂ) • (1 : M) := by
  have e : star B.element = B.element := by simp [element,star_sum]
  have h : star (P.tr (P.E B.element)) = P.tr (P.E B.element) := by
    rw [← P.tr_adjoint,← P.adjoint,e]
  have v := congrArg Complex.im h
  simp at v
  have eq : P.tr (P.E B.element) = (B.index : ℂ) := by
    apply Complex.ext
    · exact B.trace_element
    · simp; linarith
  exact B.scalar.trans (by rw [eq])

/-- The Markov trace identity on the free rank-one module. -/
theorem trace_right (a : N) :
    ∑ i, P.tr (P.E (B.b i * P.ι a * star (B.b i))) = (B.index : ℂ) * P.tr a := by
  calc
    _ = ∑ i, P.tr (P.E (star (B.b i) * B.b i * P.ι a)) := by
      exact Finset.sum_congr rfl fun i _ => by rw [P.cyclic,← mul_assoc]
    _ = P.tr (P.E (B.element * P.ι a)) := by rw [element,Finset.sum_mul,map_sum,map_sum]
    _ = _ := by rw [element_index,smul_mul_assoc,one_mul,map_smul,P.expect,map_smul,smul_eq_mul]

end Basis

end CatLib.Subfactor

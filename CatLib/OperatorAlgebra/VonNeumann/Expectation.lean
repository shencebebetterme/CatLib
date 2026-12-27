/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

public import Mathlib.Analysis.VonNeumannAlgebra.Basic
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import CatLib.OperatorAlgebra.VonNeumann.Trace
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

@[expose] public section
/-! # Conditional expectations of von Neumann algebras

Compatibility with the adjoint, the module laws and composition. -/

namespace CatLib.Subfactor

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- `E` restricts to a *conditional expectation* of the von Neumann algebra `M` onto its von
Neumann subalgebra `N`, in the general sense, for algebras with or without a trace: it maps `M`
into `N`, is complex linear and positive on `M` (for the Loewner order of bounded operators), is
a bimodule map over `N`, and fixes every element of `N`, so that it is unital. No trace or state
has to be preserved.

See more: chen-standard-lambda-lattices p.6
Convention: the von Neumann algebras need not be finite; `E` is a function on all bounded operators of which only the values on `M` are constrained; positivity is asked, not complete positivity. -/
def IsExpectation (N M : VonNeumannAlgebra H)
    (E : (H →L[ℂ] H) → (H →L[ℂ] H)) : Prop :=
  N ≤ M ∧ (∀ x ∈ M, E x ∈ N) ∧ (∀ x ∈ M, ∀ y ∈ M, E (x + y) = E x + E y) ∧
    (∀ (c : ℂ), ∀ x ∈ M, E (c • x) = c • E x) ∧ (∀ x ∈ M, 0 ≤ x → 0 ≤ E x) ∧
    (∀ a ∈ N, ∀ x ∈ M, ∀ b ∈ N, E (a * x * b) = a * E x * b) ∧ ∀ a ∈ N, E a = a

/-- `E` is faithful on `M`: an element `x` of `M` with `E (x⋆ x) = 0` vanishes.

See more: standard textbooks -/
def IsFaithfulOn (M : VonNeumannAlgebra H) (E : (H →L[ℂ] H) → (H →L[ℂ] H)) : Prop :=
  ∀ x ∈ M, E (star x * x) = 0 → x = 0

end CatLib.Subfactor

namespace CatLib.Subfactor

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {N M P : VonNeumannAlgebra H} {E F : (H →L[ℂ] H) → (H →L[ℂ] H)}

namespace IsExpectation

variable (hE : IsExpectation N M E)
include hE

/-- The target of a conditional expectation is contained in its source. -/
theorem le : N ≤ M := hE.1

/-- A conditional expectation of `M` onto `N` maps `M` into `N`. -/
theorem map_mem {x : H →L[ℂ] H} (hx : x ∈ M) : E x ∈ N := hE.2.1 x hx

/-- The values of a conditional expectation on `M` lie in `M`. -/
theorem map_mem' {x : H →L[ℂ] H} (hx : x ∈ M) : E x ∈ M := hE.1 (hE.2.1 x hx)

/-- A conditional expectation is additive on `M`. -/
theorem map_add {x y : H →L[ℂ] H} (hx : x ∈ M) (hy : y ∈ M) : E (x + y) = E x + E y :=
  hE.2.2.1 x hx y hy

/-- A conditional expectation is complex homogeneous on `M`. -/
theorem map_smul (c : ℂ) {x : H →L[ℂ] H} (hx : x ∈ M) : E (c • x) = c • E x :=
  hE.2.2.2.1 c x hx

/-- A conditional expectation maps positive elements of `M` to positive operators. -/
theorem map_nonneg {x : H →L[ℂ] H} (hx : x ∈ M) (h : 0 ≤ x) : 0 ≤ E x :=
  hE.2.2.2.2.1 x hx h

/-- The bimodule law `E (a x b) = a E(x) b` for `a`, `b` in `N` and `x` in `M`. -/
theorem map_mul_mul {a x b : H →L[ℂ] H} (ha : a ∈ N) (hx : x ∈ M) (hb : b ∈ N) :
    E (a * x * b) = a * E x * b :=
  hE.2.2.2.2.2.1 a ha x hx b hb

/-- A conditional expectation onto `N` fixes the elements of `N`. -/
theorem map_of_mem {a : H →L[ℂ] H} (ha : a ∈ N) : E a = a := hE.2.2.2.2.2.2 a ha

/-- A conditional expectation maps `0` to `0`. -/
theorem map_zero : E 0 = 0 := hE.map_of_mem (zero_mem N)

/-- A conditional expectation is unital. -/
theorem map_one : E 1 = 1 := hE.map_of_mem (one_mem N)

/-- A conditional expectation is idempotent on `M`. -/
theorem map_map {x : H →L[ℂ] H} (hx : x ∈ M) : E (E x) = E x :=
  hE.map_of_mem (hE.map_mem hx)

/-- A conditional expectation commutes with negation on `M`. -/
theorem map_neg {x : H →L[ℂ] H} (hx : x ∈ M) : E (-x) = -E x := by
  have := hE.map_smul (-1) hx
  simpa using this

/-- A conditional expectation commutes with subtraction on `M`. -/
theorem map_sub {x y : H →L[ℂ] H} (hx : x ∈ M) (hy : y ∈ M) : E (x - y) = E x - E y := by
  rw [sub_eq_add_neg, hE.map_add hx (neg_mem hy), hE.map_neg hy, sub_eq_add_neg]

/-- A conditional expectation commutes with finite sums of elements of `M`. -/
theorem map_sum {ι : Type*} (s : Finset ι) {f : ι → H →L[ℂ] H} (hf : ∀ i ∈ s, f i ∈ M) :
    E (∑ i ∈ s, f i) = ∑ i ∈ s, E (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hE.map_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      hE.map_add (hf a (Finset.mem_insert_self a s))
        (sum_mem fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- Left module law `E (a x) = a E(x)` for `a` in `N` and `x` in `M`. -/
theorem map_mul_left {a x : H →L[ℂ] H} (ha : a ∈ N) (hx : x ∈ M) : E (a * x) = a * E x := by
  have := hE.map_mul_mul ha hx (one_mem N)
  simpa using this

/-- Right module law `E (x b) = E(x) b` for `x` in `M` and `b` in `N`. -/
theorem map_mul_right {x b : H →L[ℂ] H} (hx : x ∈ M) (hb : b ∈ N) : E (x * b) = E x * b := by
  have := hE.map_mul_mul (one_mem N) hx hb
  simpa using this

/-- A conditional expectation maps self-adjoint elements to self-adjoint elements. -/
theorem isSelfAdjoint_map {a : H →L[ℂ] H} (ha : a ∈ M) (hsa : IsSelfAdjoint a) :
    IsSelfAdjoint (E a) := by
  have hr : algebraMap ℝ (H →L[ℂ] H) ‖a‖ = ((‖a‖ : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact (Complex.coe_smul ‖a‖ 1).symm
  have hrM : ((‖a‖ : ℝ) : ℂ) • (1 : H →L[ℂ] H) ∈ M := VonNeumannAlgebra.smul_mem M _ (one_mem M)
  have h1 : 0 ≤ ((‖a‖ : ℝ) : ℂ) • (1 : H →L[ℂ] H) + a := by
    have := IsSelfAdjoint.neg_algebraMap_norm_le_self a hsa
    rw [hr] at this
    exact neg_le_iff_add_nonneg'.mp this
  have h2 : 0 ≤ ((‖a‖ : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
    rw [← hr]
    exact algebraMap_nonneg _ (norm_nonneg a)
  have e1 := IsSelfAdjoint.of_nonneg (hE.map_nonneg (add_mem hrM ha) h1)
  have e2 := IsSelfAdjoint.of_nonneg (hE.map_nonneg hrM h2)
  have : E a =
      E (((‖a‖ : ℝ) : ℂ) • (1 : H →L[ℂ] H) + a) - E (((‖a‖ : ℝ) : ℂ) • (1 : H →L[ℂ] H)) := by
    rw [← hE.map_sub (add_mem hrM ha) hrM, add_sub_cancel_left]
  rw [this]
  exact e1.sub e2

/-- A conditional expectation commutes with the adjoint. -/
theorem map_star {x : H →L[ℂ] H} (hx : x ∈ M) : E (star x) = star (E x) := by
  set a : H →L[ℂ] H := (1 / 2 : ℂ) • (x + star x) with ha
  set b : H →L[ℂ] H := (-Complex.I / 2 : ℂ) • (x - star x) with hb
  have haM : a ∈ M := VonNeumannAlgebra.smul_mem M _ (add_mem hx (star_mem hx))
  have hbM : b ∈ M := VonNeumannAlgebra.smul_mem M _ (sub_mem hx (star_mem hx))
  have hsa : IsSelfAdjoint a := by
    rw [IsSelfAdjoint, ha, star_smul, star_add, star_star, add_comm]
    congr 1
    simp
  have hsb : IsSelfAdjoint b := by
    rw [IsSelfAdjoint, hb, star_smul, star_sub, star_star, ← neg_sub x (star x), smul_neg,
      ← neg_smul]
    congr 1
    simp [neg_div]
  have hx1 : x = a + Complex.I • b := by
    rw [ha, hb, smul_smul]
    have : Complex.I * (-Complex.I / 2) = 1 / 2 := by
      rw [mul_div_assoc', mul_neg, Complex.I_mul_I, neg_neg]
    rw [this, ← smul_add]
    rw [show x + star x + (x - star x) = (2 : ℂ) • x by rw [two_smul]; abel, smul_smul]
    norm_num
  have hx2 : star x = a - Complex.I • b := by
    rw [ha, hb, smul_smul]
    have : Complex.I * (-Complex.I / 2) = 1 / 2 := by
      rw [mul_div_assoc', mul_neg, Complex.I_mul_I, neg_neg]
    rw [this, ← smul_sub]
    rw [show x + star x - (x - star x) = (2 : ℂ) • star x by rw [two_smul]; abel, smul_smul]
    norm_num
  have hIb : Complex.I • b ∈ M := VonNeumannAlgebra.smul_mem M _ hbM
  have e1 : E x = E a + Complex.I • E b := by
    conv_lhs => rw [hx1]
    rw [hE.map_add haM hIb, hE.map_smul _ hbM]
  have e2 : E (star x) = E a - Complex.I • E b := by
    rw [hx2, hE.map_sub haM hIb, hE.map_smul _ hbM]
  rw [e2, e1, star_add, star_smul, (hE.isSelfAdjoint_map haM hsa).star_eq,
    (hE.isSelfAdjoint_map hbM hsb).star_eq]
  simp [sub_eq_add_neg]

end IsExpectation

/-- The composite of conditional expectations along `N ≤ M ≤ P` is a conditional expectation of
`P` onto `N`. -/
theorem IsExpectation.comp (hE : IsExpectation N M E)
    (hF : IsExpectation M P F) : IsExpectation N P (E ∘ F) := by
  refine ⟨hE.le.trans hF.le, fun x hx => hE.map_mem (hF.map_mem hx), fun x hx y hy => ?_,
    fun c x hx => ?_, fun x hx h => hE.map_nonneg (hF.map_mem hx) (hF.map_nonneg hx h),
    fun a ha x hx b hb => ?_, fun a ha => ?_⟩
  · rw [Function.comp_apply, hF.map_add hx hy, hE.map_add (hF.map_mem hx) (hF.map_mem hy)]
    rfl
  · rw [Function.comp_apply, hF.map_smul c hx, hE.map_smul c (hF.map_mem hx)]
    rfl
  · rw [Function.comp_apply, hF.map_mul_mul (hE.le ha) hx (hE.le hb),
      hE.map_mul_mul ha (hF.map_mem hx) hb]
    rfl
  · rw [Function.comp_apply, hF.map_of_mem (hE.le ha), hE.map_of_mem ha]

end CatLib.Subfactor

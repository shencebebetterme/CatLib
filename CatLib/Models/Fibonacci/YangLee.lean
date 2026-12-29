/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 13:31:36 +08:00
-/
module

public import CatLib.Models.Fibonacci.Conjugate
public import CatLib.Models.SlTwo.LowLevels
public import CatLib.Modular.VerlindeOver
public import CatLib.TensorCategory.Ribbon.BraidedTrace
public import CatLib.TensorCategory.Unitary.Modular

/-! # The Yang–Lee modular category

A complex field endomorphism carrying √5 to −√5 gives the Yang–Lee
conjugate of Fibonacci. Its nontrivial line has negative ribbon dimension,
ruling out a ribbon equivalence to a unitary modular category.

The statements are adapted from quantum-topology 4934c65, R1240,
copyright 2026 Anthropic PBC, Apache-2.0.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory
namespace CatLib.Fibonacci
open Label FusionCenter
set_option backward.isDefEq.respectTransparency false

theorem dimension_tau : dimension tau = (((1 + Real.sqrt 5) / 2 : ℝ) : ℂ) := by
  simp [dimension, u]
  ring

theorem twist_tau : (twist tau : ℂ) = Complex.exp (4 * Real.pi * Complex.I / 5) := by
  rw [← SlTwo.twist_fibonacci, SlTwo.twist_def]
  congr 1
  norm_num [SlTwo.fibonacciWeight]
  ring

/-- The trace of the nontrivial line is fixed by its twist, up to reversing
the braiding. -/
theorem twist_add_inv_tau :
    (twist tau : ℂ) + (twist tau : ℂ)⁻¹ = -dimension tau := by
  let x := Real.pi - Real.pi / 5
  rw [twist_tau, dimension_tau, show 4 * (Real.pi : ℂ) * Complex.I / 5 =
    (x : ℂ) * Complex.I by unfold x; push_cast; ring,
    ← Complex.exp_neg, ← neg_mul, ← Complex.ofReal_neg,
    Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
  unfold x
  rw [Real.cos_pi_sub, Real.cos_pi_div_five]
  push_cast
  ring

namespace Conjugate
variable (σ : ℂ →+* ℂ)
variable [RigidCategory (Category σ)]

/-- Twist eigenvalues on the actual homogeneous lines. -/
theorem twist_line (a : Label) :
    let X : Category σ := GradedVec.line ℂ a
    (ribbon σ).θ.hom.app X = σ (twist a : ℂ) • 𝟙 X := by
  apply FusionChannels.from_line_ext
  rfl

/-- Ribbon dimensions of the two simple classes. -/
theorem simple_dimension (a : Label) :
    ribbonSimpleDimension (ribbon σ) (labels σ a) = σ (dimension a) := by
  let : FusionCategory ℂ (Category σ) := .ofExisting ℂ _
  rw [ribbonSimpleDimension, ← sMatrix_vacuum_over]
  exact congrFun (congrFun (sMatrix_eq σ) vacuum) a

/-- Normalization by square roots of the two categorical dimensions
introduces exactly the sign comparing those square roots. -/
theorem normalized_sMatrix [RigidCategory (Category (RingHom.id ℂ))]
    [Fintype (SimpleClass (Category σ))]
    [Fintype (SimpleClass (Category (RingHom.id ℂ)))] (D E : ℂ)
    (hD : D ^ 2 = ∑ i, ribbonSimpleDimension (ribbon (RingHom.id ℂ)) i ^ 2)
    (hE : E ^ 2 = ∑ i, ribbonSimpleDimension (ribbon σ) i ^ 2) :
    ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ σ D = ε * E ∧ ∀ a b : Label,
      (ribbon σ).sMatrix ℂ (labels σ a) (labels σ b) / E =
        ε * σ ((ribbon (RingHom.id ℂ)).sMatrix ℂ
          (labels (RingHom.id ℂ) a) (labels (RingHom.id ℂ) b) / D) := by
  have sq : σ D ^ 2 = E ^ 2 := by
    rw [← map_pow, hD, hE, ← Equiv.sum_comp (labels (RingHom.id ℂ)),
      ← Equiv.sum_comp (labels σ), map_sum]
    simp only [simple_dimension, RingHom.id_apply, map_pow]
  have h (ρ : ℂ →+* ℂ) [RigidCategory (Category ρ)] (a b : Label) :
      (ribbon ρ).sMatrix ℂ (labels ρ a) (labels ρ b) = ρ (S a b) :=
    congrFun (congrFun (sMatrix_eq ρ) a) b
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with plus | minus
  · exact ⟨1, Or.inl rfl, by simpa using plus, fun a b => by simp [h, map_div₀, plus]⟩
  · exact ⟨-1, Or.inr rfl, by simpa using minus, fun a b => by simp [h, map_div₀, minus, div_neg]⟩

variable (hσ : σ (Real.sqrt 5 : ℂ) = -(Real.sqrt 5 : ℂ))
include hσ

omit [RigidCategory (Category σ)] in
theorem yangLee_dimension :
    σ (dimension tau) = (((1 - Real.sqrt 5) / 2 : ℝ) : ℂ) := by
  rw [dimension_tau]
  push_cast
  rw [map_div₀, map_add, map_one, map_ofNat, hσ, sub_eq_add_neg]

omit [RigidCategory (Category σ)] in
/-- The two possible conjugate phases correspond to the two choices of braiding. -/
theorem yangLee_twist :
    σ (twist tau : ℂ) = Complex.exp (2 * Real.pi * Complex.I / 5) ∨
    σ (twist tau : ℂ) = Complex.exp (-(2 * Real.pi * Complex.I / 5)) := by
  let w := Complex.exp (2 * Real.pi * Complex.I / 5)
  have sum (x : ℝ) : Complex.exp (x * Complex.I) + (Complex.exp (x * Complex.I))⁻¹ =
      2 * (Real.cos x : ℂ) := by
    rw [← Complex.exp_neg, ← neg_mul, ← Complex.ofReal_neg,
      Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  have t := twist_add_inv_tau
  have z : w + w⁻¹ = -σ (dimension tau) := by
    rw [yangLee_dimension σ hσ]
    unfold w
    rw [show 2 * (Real.pi : ℂ) * Complex.I / 5 =
      ((2 * (Real.pi / 5) : ℝ) : ℂ) * Complex.I by push_cast; ring, sum, Real.cos_two_mul,
      Real.cos_pi_div_five]
    norm_cast
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  have e := congrArg σ t
  rw [map_add, map_inv₀, map_neg, ← z] at e
  rw [Complex.exp_neg]
  apply or_iff_not_imp_left.mpr
  intro ne
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (σ (twist tau : ℂ) - w) *
      (σ (twist tau : ℂ) - w⁻¹) = 0 from ?_)).resolve_left (sub_ne_zero.mpr ne)
  have hn : σ (twist tau : ℂ) ≠ 0 := (map_ne_zero_iff σ σ.injective).mpr (twist tau).ne_zero
  have hw : w ≠ 0 := Complex.exp_ne_zero _
  linear_combination σ (twist tau : ℂ) * e + inv_mul_cancel₀ hw - inv_mul_cancel₀ hn

/-- Even a linear braided equivalence preserving only the twist on the
nontrivial line cannot have a unitary ribbon target. -/
theorem yangLee_not_unitary {E : Type*} [CategoryTheory.Category E] [FusionCategory ℂ E]
    [BraidedCategory E] [DaggerCategory E] (s : RibbonStructure E) (hs : IsUnitaryRibbon s)
    (F : Category σ ⥤ E) [F.Braided] [F.Additive] [F.Linear ℂ] [F.IsEquivalence] :
    let X : Category σ := GradedVec.line ℂ tau
    F.map ((ribbon σ).θ.hom.app X) ≠ s.θ.hom.app (F.obj X) := by
  intro X ht
  have : Simple X := inferInstanceAs (Simple (GradedVec.line ℂ tau))
  have : Simple (F.obj X) := simple_obj F X
  obtain ⟨d,hd,h⟩ := hs.dimension_positive (F.obj X)
  have tr := (ribbon σ).trace_braided s F (𝟙 X) ht
  rw [F.map_id, trace_line, Functor.map_smul, F.map_id, Linear.smul_comp,
    Category.id_comp, Linear.comp_smul, Functor.Monoidal.ε_η] at tr
  have eq : σ (dimension tau) = (d : ℂ) := by
    apply (TensorCategory.unitEndEquiv (k := ℂ) (C := E)).injective
    rw [← h, (TensorCategory.unitEndEquiv (k := ℂ) (C := E)).apply_symm_apply]
    exact End.ext tr.symm
  rw [yangLee_dimension σ hσ] at eq
  have he := Complex.ofReal_injective eq
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), Real.sqrt_nonneg 5]

end Conjugate
end CatLib.Fibonacci

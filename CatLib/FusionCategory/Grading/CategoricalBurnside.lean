/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:56:14 +08:00
-/
module

public import CatLib.FusionCategory.Grading.SolvableInvertible
public import CatLib.FusionCategory.Grading.TwoPrimeAdjoint
public import CatLib.FusionCategory.Grading.TwoPrimeTannakian
public import CatLib.FusionCategory.Grading.TwoPrimeNonintegral
public import CatLib.FusionCategory.Grading.TwoPrimeSolvability
public import CatLib.FusionCategory.Witt.IntegralPrimePower
public import CatLib.FusionCategory.Center.MugerNondegenerate

/-! # The categorical Burnside theorem (EGNO 9.15.9)

Induct on the global FP dimension. A nonintegral category has a
faithful binary grading. In the integral case the center either is
nilpotent, giving a group-theoretical category, or contains a
nontrivial Tannakian subcategory. In the latter case a Morita partner
admits a faithful grading by a solvable group with smaller neutral
component. This includes equal primes and zero exponents.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center FusionCategory.center
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe w v
variable {k : Type w} [Field k] [IsAlgClosed k]

private theorem binary_card : 1 < Nat.card (Multiplicative (ZMod 2)) := by
  rw [Nat.card_eq_fintype_card]
  simp

theorem integral_or_binary_grading {C : Type*} [Category* C] [FusionCategory k C]
    [Fintype (SimpleClass C)] (weak : IsWeaklyIntegralFusion (C := C) k) :
    IsIntegralFusion (C := C) k ∨
      ∃ γ : FusionGrading k C (Multiplicative (ZMod 2)), γ.IsFaithful := by
  by_cases h : ∀ i : SimpleClass C, ∃ n : ℤ, fusionFPDim k i.rep = n
  · choose d hd using h
    left
    intro X
    refine ⟨∑ j : SimpleClass C, (Module.finrank k (j.rep ⟶ X) : ℤ) * d j,?_⟩
    rw [fusionFPDim_sum_simples]
    simp [hd]
  · push Not at h
    obtain ⟨i,hi⟩ := h
    exact Or.inr (weak.exists_binary_grading i hi)

variable [CharZero k] {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
include hp hq

private theorem solvable_of_two_prime_step {C : Type (v+1)} [Category.{v} C] [FusionCategory k C]
    {a b : ℕ} (dim : fusionGlobalFPDim (C := C) k = ((p ^ a * q ^ b : ℕ) : ℝ))
    (ih : ∀ (D : Type (v+1)) [Category.{v} D] [FusionCategory k D] (i j : ℕ),
      p ^ i * q ^ j < p ^ a * q ^ b → fusionGlobalFPDim (C := D) k = ((p ^ i * q ^ j : ℕ) : ℝ) →
        IsSolvableFusion k D) : IsSolvableFusion k C := by
  let := SimpleClass.fintype k C
  have weak : IsWeaklyIntegralFusion (C := C) k :=
    ⟨((p ^ a * q ^ b : ℕ) : ℤ),by rw [Int.cast_natCast,dim]⟩
  rcases integral_or_binary_grading weak with integral | ⟨γ,hf⟩
  · let : BraidedFusionCategory k (Center C) := .ofExisting k _
    have square : fusionGlobalFPDim (C := Center C) k = ((p ^ (a*2) * q ^ (b*2) : ℕ) : ℝ) := by
      simp only [globalFPDim_center k,dim,pow_mul,Nat.cast_mul,Nat.cast_pow,mul_pow]
    have z : IsIntegralFusion (C := Center C) k := integral_center (k := k) (C := C) integral
    have nd : IsMugerNondegenerate (Center C) := isMugerNondegenerate_center (C := C) k
    rcases nilpotent_or_tannakian_of_two_prime_dimension (k := k) (C := Center C)
        (a := a*2) (b := b*2) nd z hp hq square with nil | tan
    · exact (groupTheoretical_of_integral_nilpotent_center (k := k) (C := C) integral nil).solvable_of_two_prime_dimension hp hq dim
    · exact solvable_of_two_prime_tannakian hp hq dim tan ih
  · exact γ.solvable_of_two_prime hf hp hq dim binary_card ih

private theorem solvable_of_two_prime_induction (n : ℕ)
    (C : Type (v+1)) [Category.{v} C] [FusionCategory k C] (a b : ℕ)
    (eq : p ^ a * q ^ b = n)
    (dim : fusionGlobalFPDim (C := C) k = ((p ^ a * q ^ b : ℕ) : ℝ)) :
    IsSolvableFusion k C := by
  induction n using Nat.strong_induction_on generalizing C a b with
  | h n ih =>
    apply solvable_of_two_prime_step hp hq dim
    intro D c f i j lt dim'
    exact ih _ (eq ▸ lt) D i j rfl dim'

/-- EGNO 9.15.9. Every fusion category of dimension pᵃ qᵇ is solvable. -/
theorem solvable_of_two_prime_dimension {C : Type*} [Category.{v} C] [FusionCategory k C]
    {a b : ℕ} (dim : fusionGlobalFPDim (C := C) k = ((p ^ a * q ^ b : ℕ) : ℝ)) :
    IsSolvableFusion k C := by
  obtain ⟨M,e,lin,⟨mon⟩⟩ := FusionCategory.exists_equivalentModel.{v,w,v+1} k C
  let : e.functor.Additive := Functor.additive_of_preserves_binary_products _
  have size := (fusionGlobalFPDim_equivalence k e).trans dim
  exact (HaveEquivalentCenters.ofTensorEquivalence e).symm.solvable
    (solvable_of_two_prime_induction hp hq _ M.carrier a b rfl size)

/-- A nontrivial fusion category of two-prime dimension contains a
nontrivial invertible object. This consequence of solvability removes
integrality and nondegeneracy from EGNO 9.15.7 (quantum-topology R158). -/
theorem exists_nontrivial_invertible_of_two_prime_dimension
    {C : Type*} [Category* C] [FusionCategory k C] {a b : ℕ} (pos : 0 < a + b)
    (dim : fusionGlobalFPDim (C := C) k = ((p ^ a * q ^ b : ℕ) : ℝ)) :
    ∃ X : C, IsTensorInvertible X ∧ ¬ Nonempty (X ≅ 𝟙_ C) := by
  have large : 1 < p ^ a * q ^ b := by
    by_cases ha : a = 0
    · simpa [ha] using one_lt_pow₀ hq.one_lt (show b ≠ 0 from by omega)
    · exact (one_lt_pow₀ hp.one_lt ha).trans_le (Nat.le_mul_of_pos_right _ (pow_pos hq.pos b))
  apply (solvable_of_two_prime_dimension hp hq dim).exists_invertible
  rw [dim]
  exact_mod_cast large.ne'

end CatLib

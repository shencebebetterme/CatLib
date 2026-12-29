/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:41:21 +08:00
-/
module

public import CatLib.FusionCategory.Grading.TransparentStabilizer
public import CatLib.FusionCategory.Grading.TambaraYamagamiDimension
public import CatLib.FusionCategory.Dimension.DivisibleCharacter

/-!
# A common transparent prime stabilizer forces integrality

In a braided fusion category one can condense a transparent subgroup
fixing a simple without choosing a pivotal structure. Applying the
prime-index criterion to the free functor then gives the dimension
divisibility used in the fixed-simple case of Palcoux, *Grothendieck rings
of complex fusion categories: rank 5*, Lemma 7.1.
-/

@[expose] public section
noncomputable section
namespace CatLib.ClosedSimpleClasses
open CategoryTheory MonoidalCategory
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {C : Type*} [CategoryTheory.Category.{0} C] [BraidedFusionCategory ℂ C] [Fintype (SimpleClass C)]
set_option quotPrecheck false
local notation "I" => SimpleClass C
local notation "P" => invertibles ℂ C
local notation "Z" => (⊤ : ClosedSimpleClasses ℂ C).centralizer

/-- Division by the order of a transparent prime stabilizer preserves
algebraic integrality of the Frobenius–Perron dimension. -/
theorem integral_ratio_of_prime_stabilizer (Q : ClosedSimpleClasses ℂ C)
    (central : Q ≤ Z) {p : ℕ} (prime : p.Prime) (size : Q.fpDim = p)
    (i : I) (st : Q ≤ leftStabilizer ℂ i.rep) :
    IsIntegral ℤ (fusionFPDim ℂ i.rep / (p : ℝ)) := by
  let := Q.symmetryOfTransparent central
  have pos := Q.positive_of_stabilizer central i st
  obtain ⟨A,mon,et,qa,dim⟩ := Q.exists_regular_algebra central pos.isTannakian
  let := et.1.1
  let := RightModules.rigid ℂ A et.1.2
  let := RightModules.fusion ℂ A et
  apply prime_ratio_of_isotypic ℂ (rightModuleMonad A).free (rightModuleMonad A).adj prime
  · intro M
    rw [← size,← dim]
    exact RightModules.fpDim_carrier ℂ A et M
  · exact tensor_stabilizer_isotypic i ((property_le_iff ..).mpr st A qa)

/-- The transparent invertibles have prime order and fix all noninvertibles. -/
theorem integral_of_prime_invertibles {p : ℕ} (prime : p.Prime) (size : (P).fpDim = p)
    (central : (P) ≤ Z) (fix : ∀ i : I, ¬ IsTensorInvertible i.rep →
      (P) ≤ leftStabilizer ℂ i.rep) :
    IsIntegralFusion (C := C) ℂ ∧ ∀ i : I, ¬ IsTensorInvertible i.rep →
      ∃ n : ℕ, fusionFPDim ℂ i.rep = (p : ℝ) * n := by
  let s := Finset.univ.filter (P).mem
  have n : s.card = p := by
    have e := (fpDim_eq_card_of_invertible ℂ (P) (fun _ hi => hi)).symm.trans size
    exact_mod_cast e
  have div (i : I) (h : ¬ IsTensorInvertible i.rep) :=
    integral_ratio_of_prime_stabilizer (P) central prime size i (fix i h)
  have int := integral_of_divisible_dimensions s (n.symm ▸ prime.one_lt)
    (fun i hi => fusionFPDim_rep_of_invertible ℂ i (Finset.mem_filter.mp hi).2)
    (fun i hi => by rw [n]; exact div i (fun a => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,a⟩)))
  refine ⟨int,fun i hi => ?_⟩
  obtain ⟨m,hm⟩ := int i.rep
  have pos : 0 < m := by exact_mod_cast hm ▸ fusionFPDim_rep_pos ℂ i
  have eq : fusionFPDim ℂ i.rep = (m.toNat : ℝ) := by
    rw [hm]
    exact_mod_cast (Int.toNat_of_nonneg pos.le).symm
  have dvd : p ∣ m.toNat :=
    dvd_of_integral_natCast_div (K := ℝ) prime.ne_zero (by rw [← eq]; exact div i hi)
  obtain ⟨a,ha⟩ := dvd
  exact ⟨a,by rw [eq,ha,Nat.cast_mul]⟩

end CatLib.ClosedSimpleClasses

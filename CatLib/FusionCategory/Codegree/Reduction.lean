/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:23:45 +08:00
-/
module

public import CatLib.FusionCategory.Codegree.DistinguishedRows
public import Mathlib.RingTheory.Ideal.GoingUp

/-!
# Reduction of a complete character table at a prime

A character whose formal codegree lies in the prime ideal cannot be
isolated in the reduced character table. We multiply differences of
evaluations to separate it from all other rows. The coefficient at
the unit would be integral, contradicting reduction at that prime.

This is the interpolation argument of S. Palcoux, *Grothendieck rings
of complex fusion categories, rank 5*, §12.2, p. 23, for arbitrary
complete tables over the complex numbers.
-/

@[expose] public section
noncomputable section
namespace CatLib.Codegree
open CategoryTheory MonoidalCategory CharacterProjector GrothendieckRing
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 580000

local notation "A" => (integralClosure ℤ ℂ)
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "R" => (GrothendieckRing C →+* ℂ)

/-- The value of a row, regarded as an algebraic integer. -/
def integralValue (χ : R) (X : C) : A :=
  ⟨χ (of X),grothendieck_character_isIntegral _ _⟩

/-- Two rows with the same reduction at the given ideal. -/
def SameReduction (M : Ideal A) (χ ψ : R) : Prop :=
  ∀ X : C, integralValue χ X - integralValue ψ X ∈ M

variable {M : Ideal A} {χ ψ ξ : GrothendieckRing C →+* ℂ}

theorem SameReduction.symm (h : SameReduction M χ ψ) : SameReduction M ψ χ :=
  fun X => by rw [← neg_sub]; exact M.neg_mem (h X)

theorem SameReduction.trans (h : SameReduction M χ ψ) (k : SameReduction M ψ ξ) :
    SameReduction M χ ξ := fun X => by
  rw [← sub_add_sub_cancel _ (integralValue ψ X) _]
  exact M.add_mem (h X) (k X)


/-- A norm or rational multiple of a difference of congruent rows
is divisible by the residue characteristic. -/
theorem SameReduction.dvd (h : SameReduction M χ ψ) {p : ℕ}
    (under : M.under ℤ = Ideal.span {(p:ℤ)}) (X : C)
    {w : ℂ} (iw : IsIntegral ℤ w) {z : ℤ} (e : (χ (of X) - ψ (of X)) * w = z) :
    (p:ℤ) ∣ z := by
  rw [← Ideal.mem_span_singleton,← under]
  change algebraMap ℤ A z ∈ M
  have eq : algebraMap ℤ A z =
      (integralValue χ X - integralValue ψ X) * (⟨w,iw⟩ : A) := by
    apply Subtype.ext
    change (z:ℂ) = (χ (of X) - ψ (of X)) * w
    exact e.symm
  rw [eq]
  exact M.mul_mem_right _ (h X)

theorem SameReduction.dvd_sub (h : SameReduction M χ ψ) {p : ℕ}
    (under : M.under ℤ = Ideal.span {(p:ℤ)}) (X : C)
    {x y : ℤ} (a : χ (of X) = x) (b : ψ (of X) = y) : (p:ℤ) ∣ x-y :=
  h.dvd under X isIntegral_one (by rw [a,b,mul_one,Int.cast_sub])

private def IntegralWeighted (e : I ≃ R) (w : I → A) : Prop :=
  ∀ X : C, IsIntegral ℤ (∑ i, (w i:ℂ) * e i (of X) / dualCodegree (e i))

private theorem IntegralWeighted.difference {e : I ≃ R} {w : I → A}
    (h : IntegralWeighted e w) (ψ : R) (Y : C) :
    IntegralWeighted e (fun i => w i * (integralValue (e i) Y - integralValue ψ Y)) := by
  intro X
  convert (h (Y ⊗ X)).sub ((grothendieck_character_isIntegral ψ (of Y)).mul (h X)) using 1
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [of_tensor,map_mul]
  change (w i:ℂ) * (e i (of Y) - ψ (of Y)) * e i (of X) / dualCodegree (e i) = _
  ring

/-- A full table admits interpolation at any row that is separated
from the others modulo the prime ideal. -/
private theorem interpolation (e : I ≃ R) (i : I) (m : M.IsPrime)
    (sep : ∀ j, j ≠ i → ¬ SameReduction M (e i) (e j))
    (s : Finset I) (out : i ∉ s) :
    ∃ w : I → A, IntegralWeighted e w ∧ w i ∉ M ∧ ∀ j ∈ s, w j = 0 := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 1,?_,m.one_notMem,by simp⟩
    intro X
    change IsIntegral ℤ (∑ j, (1:ℂ) * e j (of X) / dualCodegree (e j))
    simp only [one_mul,full_unit_object e e.injective]
    exact isIntegral_natCast _
  | @insert j s _ ih =>
    rw [Finset.mem_insert,not_or] at out
    obtain ⟨w,hw,wi,zero⟩ := ih out.2
    obtain ⟨Y,hy⟩ := not_forall.mp (sep j (Ne.symm out.1))
    refine ⟨_,hw.difference (e j) Y,m.mul_notMem wi hy,?_⟩
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl|a
    · simp
    · rw [zero _ a,zero_mul]

/-- A row cannot be isolated in the reduction of a complete table
at a prime dividing its codegree. -/
theorem exists_sameReduction (e : I ≃ R) (m : M.IsPrime) (χ : R)
    {f : A} (hf : dualCodegree χ = (f:ℂ)) (div : f ∈ M) :
    ∃ ψ : R, ψ ≠ χ ∧ SameReduction M χ ψ := by
  obtain ⟨i,rfl⟩ := e.surjective χ
  by_contra! sep
  obtain ⟨w,h,wi,zero⟩ := interpolation e i m
    (fun j ne => sep _ (e.injective.ne ne)) (Finset.univ.erase i) (by simp)
  have a := h (𝟙_ C)

  rw [Finset.sum_eq_single i (fun j hj hji => by
    rw [zero j (Finset.mem_erase.mpr ⟨hji,hj⟩)]
    simp) (by simp),of_unit,map_one,mul_one,hf] at a
  have nz : (f:ℂ) ≠ 0 := by
    rw [← hf]
    exact fun t => (InducedUnit.dualCodegree_positive _).ne' (congrArg Complex.re t)
  have eq : w i = (⟨(w i:ℂ)/(f:ℂ),a⟩ : A) * f := by
    apply Subtype.ext
    exact (div_mul_cancel₀ _ nz).symm
  exact wi (eq.symm ▸ M.mul_mem_left _ div)

/-- Rational codegrees divisible by a prime have a distinct row
with the same reduction, at every ideal over that prime. -/
theorem exists_sameReduction_of_nat (e : I ≃ R) (m : M.IsPrime) {p : ℕ}
    (under : M.under ℤ = Ideal.span {(p:ℤ)}) (χ : R)
    {f : ℕ} (hf : dualCodegree χ = f) (div : p ∣ f) :
    ∃ ψ : R, ψ ≠ χ ∧ SameReduction M χ ψ := by
  apply exists_sameReduction e m χ (f := f) (by simpa using hf)
  have h : (f:ℤ) ∈ M.under ℤ := by
    rw [under,Ideal.mem_span_singleton]
    exact_mod_cast div
  change algebraMap ℤ A (f:ℤ) ∈ M at h
  simpa using h

/-- A prime ideal of the complex algebraic integers over a rational prime. -/
theorem prime_above {p : ℕ} (hp : p.Prime) :
    ∃ M : Ideal A, M.IsPrime ∧ M.under ℤ = Ideal.span {(p:ℤ)} := by
  have : (Ideal.span {(p:ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero)).mpr
      (Nat.prime_iff_prime_int.mp hp)
  exact Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain _ (by
    intro z hz
    rw [RingHom.mem_ker] at hz
    have e := (FaithfulSMul.algebraMap_injective ℤ A) (hz.trans (map_zero _).symm)
    rw [e]
    exact Ideal.zero_mem _)

end CatLib.Codegree

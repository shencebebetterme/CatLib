/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 17:59:15 +08:00
-/
module

public import CatLib.Modular.WZW.Realizable
public import CatLib.Modular.WZW.HighestStraightening
public import CatLib.HopfAlgebra.Quantum.WeightCyclic

/-! # The highest line and the integral height filtration

The integral exponent of the pivot increases by twice the symmetrizer
on every simple root. A nontrivial lowering word therefore lies strictly
below the highest line. Straightening in the universal module shows
that projection onto this line is given by a scalar independent of the
module realizing the bounded highest vector.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW
open CategoryTheory Module QuantumGroup QuantumGroup.Lusztig
open scoped Classical
set_option backward.isDefEq.respectTransparency false

namespace DynkinType
variable (t : DynkinType)
local notation "L" => Fin t.rank → ℤ

/-- Integral height measured by the pivot word before specializing the parameter. -/
def height : (L) →+ ℤ where
  toFun := t.wordExponent t.pivotWord
  map_zero' := by simp [wordExponent]
  map_add' a b := by
    suffices ∀ w, t.wordExponent w (a+b) = t.wordExponent w a + t.wordExponent w b from
      this t.pivotWord
    intro w
    induction w with
    | nil => simp [wordExponent]
    | cons i w ih =>
      change (t.d i : ℤ) * (a i + b i) + t.wordExponent w (a+b) =
        t.d i * a i + t.wordExponent w a + (t.d i * b i + t.wordExponent w b)
      rw [mul_add, ih]
      abel

theorem height_simple (i : Fin t.rank) : t.height (t.cartan i) = (t.d i : ℤ) * 2 :=
  t.pivotWord_pairing 0 i

theorem height_lower (k : ℕ) (i : Fin t.rank) (n : ℕ) (hn : 0 < n) :
    t.height (displacement (t.quantumDatum k) .neg i n) < 0 := by
  have e : displacement (t.quantumDatum k) .neg i n = -(n • t.cartan i) := by
    ext j
    simp [displacement_neg]
  rw [e, map_neg, map_nsmul, height_simple, nsmul_eq_mul, neg_lt_zero]
  have := t.d_pos i
  positivity

end DynkinType

namespace Weight
variable {t : DynkinType} {k : ℕ} (a : Weight t k)
local notation "D" => t.quantumDatum k
local notation "L" => Fin t.rank → ℤ

/-- Integral coordinates of an alcove label, viewed as a grading degree. -/
def degree : L := fun i => (a.val i : ℤ)

theorem degree_injective : Function.Injective (degree (t := t) (k := k)) := by
  intro a b e
  apply Subtype.ext
  funext i
  exact Int.ofNat_inj.mp (congrFun e i)

variable {X : t.WeightModules k} {x : X.obj.V}

/-- At or above the highest height, the only contribution from the
negative part is the counit applied to its constant term. -/
theorem proj_negative {ℓ : ℕ} (a : Weight t ℓ) (h : GradedHighest a.val X x) {f : t.restricted k}
    (hf : f ∈ rootPart (D) .neg) (b : L) (hb : t.height a.degree ≤ t.height b) :
    X.p.proj b (X.obj.ρ f x) =
      specializedAugmentation (D) f • (if a.degree = b then x else 0) := by
  revert b
  refine rootPart_induction (D) .neg (P := fun g => ∀ b, t.height a.degree ≤ t.height b →
    X.p.proj b (X.obj.ρ g x) =
      specializedAugmentation (D) g • (if a.degree = b then x else 0)) hf ?_ ?_ ?_ ?_
  · intro b _
    rw [map_one, map_one, Module.End.one_apply, one_smul]
    have e := X.p.projectors.apply_of_mem (b := a.degree) ⟨x,h.proj⟩ b
    by_cases he : a.degree = b
    · rw [ite_eq_left he] at e ⊢
      exact e
    · rw [ite_eq_right he] at e ⊢
      exact e
  · intro r f ih b hb
    rw [map_smul, LinearMap.smul_apply, map_smul, ih b hb, map_smul, smul_eq_mul, smul_smul]
  · intro f g ih ig b hb
    rw [map_add, LinearMap.add_apply, map_add, ih b hb, ig b hb, map_add, add_smul]
  · intro i n f ih b hb
    by_cases hn : n = 0
    · rw [hn, dp_zero, one_mul]
      exact ih b hb
    have he : t.height a.degree < t.height (b - displacement (D) .neg i n) := by
      rw [map_sub]
      have := t.height_lower k i n (Nat.pos_of_ne_zero hn)
      omega
    rw [map_mul, Module.End.mul_apply, WeightModule.proj_dp, ih _ he.le,
      ite_eq_right (fun e => he.ne (congrArg t.height e)), smul_zero, map_zero,
      map_mul, counit_dp, ite_eq_right hn, zero_mul, zero_smul]

section
variable {ℓ : ℕ} (a : Weight t ℓ)
  (hf : ∀ i, quantumFactorial ((t.quantumDatum k).param i) (a.val i) ≠ 0)
include hf

/-- The parameter level and the label bound can differ at the affine wall. -/
theorem uniform_lowering_of_factorial (r : t.restricted k) :
    ∃ f ∈ rootPart (D) .neg, ∀ (X : t.WeightModules k) (x : X.obj.V),
      GradedHighest a.val X x → X.obj.ρ f x = X.obj.ρ r x := by
  obtain ⟨f,hf',e⟩ := project_negative (D) a.val hf r
  refine ⟨f,hf', fun X x h => ?_⟩
  exact congrArg (ModuleRep.linear (highestLift (D) a.val h.toBoundedHighest)).hom e

theorem exists_topCoefficient_of_factorial (r : t.restricted k) :
    ∃ c : ℂ, ∀ (X : t.WeightModules k) (x : X.obj.V), GradedHighest a.val X x →
      X.p.proj a.degree (X.obj.ρ r x) = c • x := by
  obtain ⟨f,hf',e⟩ := a.uniform_lowering_of_factorial hf r
  refine ⟨specializedAugmentation (D) f, fun X x h => ?_⟩
  rw [← e X x h, a.proj_negative h hf' _ le_rfl, ite_eq_left rfl]

/-- No other integral weight in a simple highest module has as large a height. -/
theorem eq_of_height_ge_of_factorial [Simple X] (h : GradedHighest a.val X x)
    {b : L} {y : X.obj.V} (hy : X.p.proj b y = y) (hn : y ≠ 0)
    (hb : t.height a.degree ≤ t.height b) : a.degree = b := by
  obtain ⟨r,hr⟩ := X.cyclic h.proj h.ne_zero y
  obtain ⟨f,hf,e⟩ := h.toBoundedHighest.negative_action (D) a.val hf r
  by_contra ne
  have c := a.proj_negative h hf b hb
  rw [e, hr, hy, ite_eq_right ne, smul_zero] at c
  exact hn c


end

/-- A single lowering element realizes the action of `r` on every
bounded highest vector of the given label. -/
theorem uniform_lowering (r : t.restricted k) :
    ∃ f ∈ rootPart (D) .neg, ∀ (X : t.WeightModules k) (x : X.obj.V),
      GradedHighest a.val X x → X.obj.ρ f x = X.obj.ρ r x :=
  a.uniform_lowering_of_factorial a.coord_factorial_ne_zero r

/-- The common scalar on the highest line obtained by projecting after
applying an arbitrary element of the specialized quantum group. -/
theorem exists_topCoefficient (r : t.restricted k) :
    ∃ c : ℂ, ∀ (X : t.WeightModules k) (x : X.obj.V), GradedHighest a.val X x →
      X.p.proj a.degree (X.obj.ρ r x) = c • x :=
  a.exists_topCoefficient_of_factorial a.coord_factorial_ne_zero r

/-- The highest weight space in a simple highest module is a line. -/
theorem highest_line [Simple X] (h : GradedHighest a.val X x) (y : X.obj.V) :
    ∃ c : ℂ, X.p.proj a.degree y = c • x := by
  obtain ⟨r,rfl⟩ := X.cyclic h.proj h.ne_zero y
  obtain ⟨c,e⟩ := a.exists_topCoefficient r
  exact ⟨c,e X x h⟩

/-- No other integral weight in a simple highest module has as large a height. -/
theorem eq_of_height_ge [Simple X] (h : GradedHighest a.val X x)
    {b : L} {y : X.obj.V} (hy : X.p.proj b y = y) (hn : y ≠ 0)
    (hb : t.height a.degree ≤ t.height b) : a.degree = b :=
  a.eq_of_height_ge_of_factorial a.coord_factorial_ne_zero h hy hn hb

theorem label_unique [Simple X] {b : Weight t k} {y : X.obj.V}
    (h : GradedHighest a.val X x) (g : GradedHighest b.val X y) : a = b := by
  apply degree_injective
  rcases le_total (t.height a.degree) (t.height b.degree) with e | e
  · exact a.eq_of_height_ge h g.proj g.ne_zero e
  · exact (b.eq_of_height_ge g h.proj h.ne_zero e).symm

end Weight
end CatLib.WZW

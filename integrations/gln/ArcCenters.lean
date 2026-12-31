/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 09:18:47 +08:00
-/
import integrations.gln.LineSpecialization
import CatLib.FusionCategory.Frobenius.UnramifiedTests

/-! # A marked point on a geometric cover of a polynomial curve -/

noncomputable section
namespace CatLib.Frobenius.Gln.TameLine
open PadicSections PadicSections.B PadicSections.V PadicSections.G
open External.Companion.Evaluation External.Companion.Affine External.Companion.Affine.Jets
open HE FunctionFieldLFunctionRoots₂
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
variable {J k K E : Type} [Field k] [Field K] [Field E] [Algebra k K] [IsAlgClosed K]
    [Algebra (RatFunc K) E] [Algebra K E] [IsScalarTower K (RatFunc K) E]
    [FiniteDimensional (RatFunc K) E] [Algebra.IsSeparable (RatFunc K) E]
    {w : HPlace K E} {c : K}
open Polynomial
local notation "R₀" => MvPolynomial J k

def polynomials (k K E : Type) [Field k] [Field K] [Field E] [Algebra k K]
    [Algebra (RatFunc K) E] [Algebra K E] : k[X] →+* E :=
  eval₂RingHom ((algebraMap K E).comp (algebraMap k K)) (coord K E)

def coordinates (K E : Type) [Field K] [Field E] [Algebra k K]
    [Algebra (RatFunc K) E] [Algebra K E] (f : J → k[X]) : MvPolynomial J k →+* E :=
  (polynomials k K E).comp (MvPolynomial.aeval f).toRingHom

omit [IsScalarTower K (RatFunc K) E] [IsAlgClosed K] [FiniteDimensional (RatFunc K) E]
    [Algebra.IsSeparable (RatFunc K) E] in
theorem polynomials_C (a : k) :
    polynomials k K E (C a) = algebraMap K E (algebraMap k K a) :=
  eval₂_C _ _

omit [IsScalarTower K (RatFunc K) E] [IsAlgClosed K] [FiniteDimensional (RatFunc K) E]
    [Algebra.IsSeparable (RatFunc K) E] in
theorem polynomials_X : polynomials k K E X = coord K E := eval₂_X _ _

theorem polynomials_regular (l : loc w = some c) (f : k[X]) :
    polynomials k K E f ∈ w.val := by
  induction f using Polynomial.induction_on' with
  | add f g h m => rw [map_add]; exact add_mem h m
  | monomial i a =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,polynomials_C,polynomials_X]
    exact mul_mem (w.property.1 _) (pow_mem ((coord_regular w).mp (by simp [l])) _)

theorem polynomials_value (l : loc w = some c) (f : k[X]) :
    value (curve K E) w (polynomials k K E f) = aeval c f := by
  let z := (polynomials k K E).codRestrict w.val (polynomials_regular l)
  have eq : (readAt (curve K E) w).comp z = (aeval c).toRingHom (R := k) := by
    apply Polynomial.ringHom_ext
    · intro a
      rw [RingHom.comp_apply,← read]
      change value (curve K E) w (polynomials k K E (C a)) = aeval c (C a)
      rw [polynomials_C,aeval_C]
      exact (value_iff _ _ (w.property.1 _) _).mpr (by simp)
    rw [RingHom.comp_apply,← read]
    change value (curve K E) w (polynomials k K E X) = aeval c (X : k[X])
    rw [polynomials_X,aeval_X]
    exact (value_iff _ _ ((coord_regular w).mp (by simp [l])) _).mpr ((has_value w _).mp l)
  exact (read _ w (z f)).trans (RingHom.congr_fun eq f)

theorem coordinates_zero (l : loc w = some c)
    {x : J → K} {f : J → k[X]} (eval : ∀ j, aeval c (f j) = x j) (a : R₀) :
    w.val.valuation (coordinates K E f a) < 1 ↔ MvPolynomial.aeval x a = 0 := by
  have r := polynomials_regular l (MvPolynomial.aeval f a)
  have v := (polynomials_value l (MvPolynomial.aeval f a)).trans (pullback_value c eval a)
  rw [← v,value_iff _ _ r,map_zero,sub_zero]
  rfl


theorem centers_division (l : loc w = some c)
    {x : J → K} {f : J → k[X]} (eval : ∀ j, aeval c (f j) = x j)
    (a b : R₀) (u : Jets.valuationRing (order w))
    (e : coordinates K E f a = coordinates K E f b * u.val)
    (m : MvPolynomial.aeval x b = 0) : MvPolynomial.aeval x a = 0 := by
  have hu : u.val ∈ w.val := (regular _ _ _).mp u.property
  rw [← coordinates_zero l eval,e,map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' ((w.val.valuation_le_one_iff _).mpr hu))
    ((coordinates_zero l eval b).mpr m)

omit [IsScalarTower K (RatFunc K) E] [FiniteDimensional (RatFunc K) E]
    [Algebra.IsSeparable (RatFunc K) E] in
theorem arc_shape {p n : ℕ} [Fact p.Prime] [CharP K p] [CharP E p]
    {m : J → ℕ} {f : J → k[X]}
    (h : ∀ j, ∃ u, f j = u^(p^n) + X^(p^(m j))) (c : K) :
    Shape p n m (coordinates K E f) (shift (coord K E) c) := by
  intro j
  obtain ⟨v,hv⟩ := h j
  obtain ⟨a,ha⟩ := (iterateFrobeniusEquiv K p n).surjective (c^(p^(m j)))
  change a^(p^n) = _ at ha
  refine ⟨polynomials k K E v + algebraMap K E a,?_⟩
  change polynomials k K E (MvPolynomial.aeval f (MvPolynomial.X j)) = _
  rw [MvPolynomial.aeval_X,hv,map_add,map_pow,map_pow,polynomials_X,add_pow_char_pow,
    ← map_pow (algebraMap K E),ha,map_pow (algebraMap K E),shift,sub_pow_char_pow]
  abel

end CatLib.Frobenius.Gln.TameLine

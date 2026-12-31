/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 09:20:00 +08:00
-/
import integrations.gln.ArcCenters

/-! # The arithmetic place below a marked point on a test arc -/

noncomputable section
namespace CatLib.Frobenius.Gln.TameLine
open PadicSections PadicSections.B PadicSections.V PadicSections.G
open External.Companion.Evaluation External.Companion.Affine External.Companion.Affine.Jets
open HE FunctionFieldLFunctionRoots₂
open scoped Classical
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 950000
open Polynomial
variable {k K J : Type} [Field k] [Field K] [Algebra k K]
    [Algebra (RatFunc K) (Cl (RatFunc k))]
    {N : OpenNormalSubgroup (GK (RatFunc k))} [Algebra K (extension K N)]
    [IsScalarTower K (RatFunc K) (extension K N)]
    {f : J → k[X]} {D : MvPolynomial J k}
local notation "Ω₀" => Cl (RatFunc k)
local notation "E₀" => extension K N
local notation "R₀" => MvPolynomial J k

theorem Compatible.polynomial
    (H : Compatible k K) :
    (algebraMap E₀ Ω₀).comp (polynomials k K E₀) =
      (algebraMap (RatFunc k) Ω₀).comp (algebraMap k[X] (RatFunc k)) := by
  apply Polynomial.ringHom_ext
  · intro a
    rw [RingHom.comp_apply,polynomials_C,RingHom.comp_apply,RatFunc.algebraMap_C]
    rw [IsScalarTower.algebraMap_apply K (RatFunc K) E₀]
    exact H.base a
  rw [RingHom.comp_apply,polynomials_X,RingHom.comp_apply,RatFunc.algebraMap_X]
  exact H.fix

theorem Compatible.coordinates (H : Compatible k K) (f : J → k[X]) (a : R₀) :
    algebraMap E₀ Ω₀ (TameLine.coordinates K E₀ f a) =
      algebraMap (RatFunc k) Ω₀ (Line.parameter f a) :=
  RingHom.congr_fun (H.polynomial (N := N)) (MvPolynomial.aeval f a)

variable [Finite k] [IsAlgClosed K] [FiniteDimensional (RatFunc K) (extension K N)]
    [Algebra.IsSeparable (RatFunc K) (extension K N)] {w : HPlace K (extension K N)}
    {W : ValuationSubring (Cl (RatFunc k))} {x : J → K} {c : K}

omit [Finite k] in
theorem regular_above (H : Compatible k K) (l : loc w = some c)
    (e : W.comap (algebraMap E₀ Ω₀) = w.val) (a : R₀) :
    algebraMap (RatFunc k) Ω₀ (Line.parameter f a) ∈ W := by
  rw [← H.coordinates (N := N)]
  change TameLine.coordinates K E₀ f a ∈ W.comap (algebraMap E₀ Ω₀)
  rw [e]
  exact polynomials_regular l _

theorem good_below (H : Compatible k K) (l : loc w = some c)
    (e : W.comap (algebraMap E₀ Ω₀) = w.val) (eval : ∀ j, aeval c (f j) = x j)
    (m : MvPolynomial.aeval x D ≠ 0) :
    ∃ v : HPlace k (RatFunc k), HE.below W = v.val ∧ CurveMap.Good D (Line.parameter f) v := by
  have nt : W ≠ ⊤ := fun h => w.property.2 (by rw [← e,h]; ext; simp)
  obtain ⟨v,eq⟩ := place_below nt
  have r (a) : Line.parameter f a ∈ v.val := by
    rw [← eq]
    exact regular_above H l e a
  refine ⟨v,eq,r,le_antisymm ((v.val.valuation_le_one_iff _).mpr (r _)) ?_⟩
  apply le_of_not_gt
  rw [← eq,HE.below,valuation_comap_algebraMap_lt_one_iff₂,← H.coordinates (N := N),
    ← valuation_comap_algebraMap_lt_one_iff₂,e,coordinates_zero l eval]
  exact m

end CatLib.Frobenius.Gln.TameLine

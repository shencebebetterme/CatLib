/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 09:21:44 +08:00
-/
import integrations.gln.ArcRestriction

/-! # A uniformizer on the geometric curve at an unramified arithmetic place -/

noncomputable section
namespace CatLib.Frobenius.Gln.TameLine
open PadicSections PadicSections.B PadicSections.V PadicSections.G
open External.Companion.Evaluation External.Companion.Affine External.Companion.Affine.Jets
open HE FunctionFieldLFunctionRoots₂
open scoped Classical
set_option backward.isDefEq.respectTransparency false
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
variable [Finite k] [IsAlgClosed K] [FiniteDimensional (RatFunc K) (extension K N)]
    [Algebra.IsSeparable (RatFunc K) (extension K N)] {w : HPlace K (extension K N)}
    {W : ValuationSubring (Cl (RatFunc k))} {x : J → K} {c : K}
variable [Algebra (RatFunc k) (RatFunc K)] [IsScalarTower (RatFunc k) (RatFunc K) (Cl (RatFunc k))]
    {p : ℕ} [Fact p.Prime] [CharP K p]

include p in
theorem unramified_index (H : Compatible k K) (l : loc w = some c)
    (e : W.comap (algebraMap E₀ Ω₀) = w.val) (eval : ∀ j, aeval c (f j) = x j)
    (m : MvPolynomial.aeval x D ≠ 0)
    (u : ∀ v, CurveMap.Good D (Line.parameter f) v →
      ∀ g ∈ (places k (RatFunc k)).inertia v, g ∈ N) :
    (order w).v (shift (coord K E₀) c) = 1 := by
  have : Algebra.IsAlgebraic (RatFunc K) Ω₀ :=
    Algebra.IsAlgebraic.tower_top (K := RatFunc k) _
  have : IsScalarTower (RatFunc K) (extension K N) Ω₀ :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨v,eq,good⟩ := good_below H l e eval m
  obtain ⟨d,b,_,unr,_⟩ := ramificationFromInertia_and_conjugacy.1 p Fact.out K
    (extension K N) Ω₀ W w (line (loc w)) e (lies w)
  have same := place_ramificationIndex_unique (ram w).2.2 b (unif RatFuncLinearPrimes.isFunField _)
    (unif (curve K _) w)
  rw [order_finite w l,same]
  suffices d = 1 by simp [this]
  apply unr
  intro σ h a z
  exact fixes_field N σ (u v good (σ.restrictScalars (RatFunc k)) ⟨W,eq,h,a⟩) z.val z.property

end CatLib.Frobenius.Gln.TameLine

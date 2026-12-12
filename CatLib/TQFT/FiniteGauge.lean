module

public import CatLib.TQFT.GaugeStates
public import CatLib.TQFT.GaugeCircle
public import CatLib.TQFT.FundamentalProduct
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.LinearAlgebra.Trace

/-!
# The circle trace in untwisted Dijkgraaf–Witten theory

On a connected space `X`, with finite gauge group `G`, we use based
holonomies `π₁(X,x) →* G` modulo conjugation. Restricting to `X` and
retaining the circle holonomy identifies fields on `X × S¹` with fields
on `X` carrying an automorphism. Burnside's bijection then evaluates
`Z(X × S¹)` as the trace of the identity on the state space.

This proof works for the actual product topology, with no triangulation
or presentation of the fundamental group. The count uses the component
of the basepoint. For the finite path integral see Freed–Quinn,
*Chern–Simons Theory with Finite Gauge Group*, §2 (arXiv:hep-th/9111004).
-/

@[expose] public section
noncomputable section
open scoped ContinuousMap
namespace CatLib.TQFT.FiniteGauge

variable (G : Type*) [Group G] [Finite G]
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- State functions `V(X) = k^(Hom(π₁ X,G)/G)` of the based component. -/
abbrev State (k G : Type*) [Group G] (x : X) := States k (FundamentalGroup X x) G

/-- The connected untwisted invariant `Z(X) = |Hom(π₁ X,G)| / |G|`.
As in `partition`, this is a finite count when the holonomy set is finite. -/
def invariant (x : X) : ℚ := partition (FundamentalGroup X x) G

/-- The partition function depends only on the component containing `x`. -/
theorem invariant_of_path {x y : X} (p : Path x y) : invariant G x = invariant G y :=
  partition_congr _ G (FundamentalGroup.fundamentalGroupMulEquivOfPath p)

theorem invariant_basepoint [PathConnectedSpace X] (x y : X) :
    invariant G x = invariant G y :=
  invariant_of_path G (PathConnectedSpace.somePath x y)

/-- Homotopy invariance `Z(X,x) = Z(Y,e x)` follows by transport of holonomies. -/
theorem invariant_homotopyEquiv (e : X ≃ₕ Y) (x : X) :
    invariant G x = invariant G (e x) :=
  partition_congr _ G (fundamentalHomotopyEquiv e x)

theorem invariant_homeomorph (e : X ≃ₜ Y) (x : X) :
    invariant G x = invariant G (e x) :=
  invariant_homotopyEquiv G e.toHomotopyEquiv x

variable {p : ℝ} [Fact (0 < p)]

omit [Finite G] in
/-- The cardinality identity before dividing by `|G|`. Restriction uses
`π₁(X × S¹) ≃* π₁(X) × ℤ`, followed by the commuting-holonomy bijection. -/
theorem card_circle_fields (x : X) (y : AddCircle p) :
    Nat.card (FundamentalGroup (X × AddCircle p) (x, y) →* G) =
      Nat.card (Fields (FundamentalGroup X x) G) * Nat.card G := by
  let e := (fundamentalCircleProd x y).monoidHomCongrLeftEquiv (N := G)
  rw [Nat.card_congr (e.trans ((circleHolonomy _ G).trans (fieldsWithAutomorphism _ G))),
    Nat.card_prod]

/-- Circle trace formula for a connected surface, valid for every based `X`
with finitely many `G`-holonomies. The dimension is independent of `k`. -/
theorem invariant_prod_circle (k : Type*) [Field k] (x : X) (y : AddCircle p)
    [Finite (FundamentalGroup X x →* G)] :
    invariant G (x, y) = (Module.finrank k (State k G x) : ℚ) := by
  unfold invariant partition State
  have hG : (Nat.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [card_circle_fields, Nat.cast_mul, mul_div_cancel_right₀ _ hG, states_finrank]

/-- In particular, `Z(X × S¹) = Tr(id : V(X) → V(X))` in rational coefficients. -/
theorem trace_identity (x : X) (y : AddCircle p) [Finite (FundamentalGroup X x →* G)] :
    invariant G (x, y) = LinearMap.trace ℚ (State ℚ G x) LinearMap.id := by
  rw [LinearMap.trace_id, invariant_prod_circle G ℚ]

/-- Finitely generated fundamental groups suffice for the finite path integral. -/
theorem invariant_prod_circle_of_fg (k : Type*) [Field k] (x : X) (y : AddCircle p)
    [Group.FG (FundamentalGroup X x)] :
    invariant G (x, y) = (Module.finrank k (State k G x) : ℚ) := by
  let := finite_hom_of_fg (FundamentalGroup X x) G
  exact invariant_prod_circle G k x y

section SimplyConnected
variable [SimplyConnectedSpace X]

/-- The sole flat field on a simply connected space has all of `G` as
automorphisms, giving `Z(X) = 1 / |G|`. -/
theorem invariant_simplyConnected (x : X) :
    invariant G x = (Nat.card G : ℚ)⁻¹ := by
  unfold invariant partition
  rw [Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩, Nat.cast_one, one_div]

/-- A simply connected spatial slice gives `Z(X × S¹) = 1`. -/
theorem invariant_simplyConnected_prod_circle (x : X) (y : AddCircle p) :
    invariant G (x, y) = 1 := by
  have hG : (Nat.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  unfold invariant partition
  rw [card_circle_fields, Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩,
    one_mul, div_self hG]

end SimplyConnected
end CatLib.TQFT.FiniteGauge

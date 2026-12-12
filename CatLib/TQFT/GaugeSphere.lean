module

public import CatLib.TQFT.FiniteGauge
public import CatLib.TQFT.SphereTopology

/-!
# The vacuum in finite gauge theory

The two stereographic charts give simple connectivity of `S²` and `S³`.
The normalization `Z(S³) = 1 / |G|` counts the automorphisms of the unique
field. The state space on `S²` is canonically the ground field.
-/

@[expose] public section
noncomputable section
open Metric
namespace CatLib.TQFT.FiniteGauge
variable (G : Type*) [Group G]

/-- On a simply connected spatial slice every state is constant. Evaluation
at the trivial field identifies `V(X) ≃ₗ[k] k`. -/
def vacuum (k : Type*) [Field k] {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X]
    (x : X) : State k G x ≃ₗ[k] k where
  toFun f := f (Quotient.mk _ (1 : FundamentalGroup X x →* G))
  invFun c := fun _ => c
  left_inv f := by
    funext q
    exact congrArg f (Subsingleton.elim _ q)
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The two-sphere state space is the vacuum line `V(S²) ≃ₗ[k] k`. -/
def sphereState (k : Type*) [Field k]
    (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : State k G x ≃ₗ[k] k :=
  letI := simplyConnectedSpace_sphere 0
  vacuum G k x

variable [Finite G]

/-- The finite path integral of the unit three-sphere is `Z(S³) = |G|⁻¹`. -/
theorem invariant_threeSphere (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    invariant G x = (Nat.card G : ℚ)⁻¹ := by
  have := simplyConnectedSpace_sphere 1
  exact invariant_simplyConnected G x

/-- On the product with the two-sphere, `Z(S² × S¹) = 1`. -/
theorem invariant_twoSphere_circle {p : ℝ} [Fact (0 < p)]
    (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (y : AddCircle p) :
    invariant G (x, y) = 1 := by
  have := simplyConnectedSpace_sphere 0
  exact invariant_simplyConnected_prod_circle G x y

end CatLib.TQFT.FiniteGauge

import CatLib.TQFT.GaugeSphere
import CatLib.TQFT.GaugeTorus
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum

/-! The two-element gauge group on the actual spheres, circles and tori. -/

open CatLib.TQFT.FiniteGauge Metric
noncomputable section
local notation "G" => Multiplicative (ZMod 2)

private theorem order_two : Nat.card G = 2 := by
  rw [Nat.card_congr (Multiplicative.toAdd : G ≃ ZMod 2), Nat.card_eq_fintype_card, ZMod.card]

example (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : invariant G x = 1 / 2 := by
  rw [invariant_threeSphere, order_two]
  norm_num

variable {p : ℝ} [Fact (0 < p)]

example (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (y : AddCircle p) :
    invariant G (x, y) = 1 :=
  invariant_twoSphere_circle G x y

example (x : Fin 2 → AddCircle p) : Module.finrank ℚ (State ℚ G x) = 4 := by
  rw [torus_state_finrank_comm, order_two]
  norm_num

example (x : Fin 3 → AddCircle p) : invariant G x = 4 := by
  rw [invariant_threeTorus_comm, order_two]
  norm_num

example (x : Fin 2 → AddCircle p) (y : AddCircle p) :
    invariant G (x, y) = LinearMap.trace ℚ (State ℚ G x) LinearMap.id := by
  let := Finite.of_equiv _ (basedTorusFields G x).symm
  exact trace_identity G x y

#print axioms states_finrank
#print axioms fixes_iff
#print axioms fieldsWithAutomorphism
#print axioms partition_congr
#print axioms partition_eq_sum
#print axioms invariant_of_path
#print axioms invariant_basepoint
#print axioms invariant_homotopyEquiv
#print axioms invariant_homeomorph
#print axioms card_circle_fields
#print axioms invariant_prod_circle
#print axioms invariant_prod_circle_of_fg
#print axioms trace_identity
#print axioms invariant_simplyConnected
#print axioms invariant_simplyConnected_prod_circle
#print axioms vacuum
#print axioms sphereState
#print axioms invariant_threeSphere
#print axioms invariant_twoSphere_circle
#print axioms basedTorusFields
#print axioms invariant_torus
#print axioms torus_state_finrank
#print axioms torus_state_finrank_comm
#print axioms invariant_threeTorus_comm

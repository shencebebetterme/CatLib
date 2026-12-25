/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 10:34:52 +08:00
-/
module

public import CatLib.Algebra.Cosimplicial.Central
public import CatLib.Algebra.Cosimplicial.GaugeThree

/-! # The even-left action on all cocycles through degree n+1

For the printed relation, Proposition 2 gives preservation below the last
degree, and in the last degree once n ≥ 3. See GaugeCounterexample for the
failure at n = 1.
-/

@[expose] public section
noncomputable section
namespace CatLib.Cosimplicial
open CategoryTheory SimplexCategory Simplicial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {R : Type*} [CommRing R]

variable {m n : ℕ} {A : CosimplicialObject GrpCat.{u}}

/-- Preservation, with both sides of the gauge equation ordered compatibly with the cycle. -/
theorem gauge_cycle (h : GroupCommutativeTo n A) (d : m ≤ n) {a b : A.obj ⦋m+1⦌}
    (e : Cycle A a) (g : Gauge A a b) : Cycle A b := by
  match m with
  | 0 => exact gauge_one e g
  | 1 => exact gauge_two (GroupCommutativeTo.mono h d) e g
  | 2 => exact gauge_three (GroupCommutativeTo.mono h d) e g
  | l+3 =>
    apply gauge_cycle_of_central (central_faces h _) e g
    unfold cutoff
    split <;> omega

/-- The original relation agrees below the last degree, and in all high degrees. -/
theorem related_iff_gauge_of_le (h : GroupCommutativeTo n A)
    (d : m+1 ≤ cutoff n) (a b : A.obj ⦋m+1⦌) : Related A a b ↔ Gauge A a b :=
  related_iff_gauge (central_faces h d) a b

theorem related_cycle (h : GroupCommutativeTo n A) (d : m ≤ n) (k : m+1 ≤ cutoff n)
    {a b : A.obj ⦋m+1⦌} (e : Cycle A a) (g : Related A a b) : Cycle A b :=
  gauge_cycle h d e ((related_iff_gauge_of_le h k a b).mp g)

/-- Cocycles as a subtype, also valid where the subgroup conclusion does not apply. -/
abbrev Cocycles (A : CosimplicialObject GrpCat.{u}) (m : ℕ) := {x : A.obj ⦋m⦌ // Cycle A x}

variable (h : GroupCommutativeTo n A) (d : m ≤ n)

/-- The action on actual cocycles. -/
@[instance_reducible] def cycleAction : MulAction (A.obj ⦋m⦌) (Cocycles A (m+1)) where
  smul c a := ⟨(Twisting.gaugeAction (evenHom h d) (oddHom h d)).smul c a.val,
    gauge_cycle h d a.property ⟨c, (inv_mul_cancel_right ((evenHom h d) c * a.val) ((oddHom h d) c)).symm⟩⟩
  one_smul a := Subtype.ext ((Twisting.gaugeAction (evenHom h d) (oddHom h d)).one_smul a.val)
  mul_smul c t a :=
    Subtype.ext ((Twisting.gaugeAction (evenHom h d) (oddHom h d)).mul_smul c t a.val)

/-- The pointed set of orbits, including degree n+1. -/
def Cohomology := Quotient (Twisting.gaugeSetoid (evenHom h d) (oddHom h d)
  (fun a : Cocycles A (m+1) => a.val))

def classOf (a : Cocycles A (m+1)) : Cohomology h d := Quotient.mk _ a

instance : One (Cohomology h d) := ⟨classOf h d ⟨1, cycle_one A _⟩⟩

theorem classOf_eq (a b : Cocycles A (m+1)) :
    classOf h d a = classOf h d b ↔ Gauge A a.val b.val := Quotient.eq

theorem classOf_eq_iff_orbit (a b : Cocycles A (m+1)) :
    classOf h d a = classOf h d b ↔ ∃ c, (cycleAction h d).smul c a = b := by
  rw [classOf_eq]
  exact (Twisting.gauge_iff (evenHom h d) (oddHom h d) a.val b.val).trans
    (exists_congr fun _ => ⟨fun e => Subtype.ext e, fun e => congrArg Subtype.val e⟩)

theorem classOf_surjective : Function.Surjective (classOf h d) :=
  Quotient.mk_surjective

end CatLib.Cosimplicial

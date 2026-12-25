/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 13:18:24 +08:00
-/
module

public import CatLib.Algebra.Cosimplicial.DegenerateTwo

/-! # Normalized representatives and normalized gauges in degree two
-/

@[expose] public section
noncomputable section
namespace CatLib.Cosimplicial
open CategoryTheory SimplexCategory Simplicial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {R : Type*} [CommRing R]

variable {A : CosimplicialObject GrpCat.{u}} {x y : A.obj ⦋2⦌}

/-- Trivial degeneracies. -/
def NormalTwo (A : CosimplicialObject GrpCat.{u}) (x : A.obj ⦋2⦌) : Prop :=
  A.σ 0 x = 1 ∧ A.σ 1 x = 1

theorem normalTwo_iff (h : Cycle A x) : NormalTwo A x ↔ A.σ 0 x = 1 := by
  refine ⟨And.left, fun e => ⟨e,?_⟩⟩
  rw [(degeneracies h).2, e, map_one, map_one]

theorem gauge_two_iff :
    Gauge A x y ↔ ∃ c, A.δ 0 c * A.δ 2 c * x = y * A.δ 1 c := by
  refine exists_congr fun c => ?_
  change A.δ (n := 1) 0 c * (A.δ 2 c * 1) * x = y * (A.δ 1 c * 1) ↔ _
  rw [mul_one, mul_one]

/-- Degenerating a gauge equation determines how to normalize the target. -/
theorem normal_gauge {c : A.obj ⦋1⦌}
    (h : A.δ 0 c * A.δ 2 c * x = y * A.δ 1 c) :
    A.σ 0 y = 1 ↔ A.δ 1 (A.σ 0 c) * A.σ 0 x = 1 := by
  have p : A.σ 0 (A.δ 0 c) = c :=
    ConcreteCategory.congr_hom (A.δ_comp_σ_self (n := 1) (i := 0)) _
  have q : A.σ 0 (A.δ 1 c) = c :=
    ConcreteCategory.congr_hom (A.δ_comp_σ_succ (n := 1) (i := 0)) _
  have r : A.σ 0 (A.δ 2 c) = A.δ 1 (A.σ 0 c) :=
    ConcreteCategory.congr_hom (A.δ_comp_σ_of_gt (n := 0) (i := 1) (j := 0) (by decide)) _
  have e := congrArg (A.σ 0) h
  rw [map_mul, map_mul, map_mul, p, q, r, mul_assoc] at e
  exact ⟨fun h => mul_left_cancel (e.trans (by rw [h, one_mul, mul_one])),
    fun h => mul_right_cancel (e.symm.trans (by rw [h, one_mul, mul_one]))⟩

theorem normal_gauge_iff (hx : NormalTwo A x) (hy : NormalTwo A y) :
    Gauge A x y ↔ ∃ c, A.σ 0 c = 1 ∧ A.δ 0 c * A.δ 2 c * x = y * A.δ 1 c := by
  rw [gauge_two_iff]
  refine exists_congr fun c => ⟨fun e => ⟨?_,e⟩,And.right⟩
  have p := (normal_gauge e).mp hy.1
  rw [hx.1, mul_one] at p
  exact (show A.σ 0 (A.δ 1 (A.σ 0 c)) = A.σ 0 c from
    ConcreteCategory.congr_hom (A.δ_comp_σ_succ (n := 0) (i := 0)) _).symm.trans
      ((congrArg (A.σ 0) p).trans (map_one _))

variable {n : ℕ} (h : GroupCommutativeTo n A) (d : 1 ≤ n)

/-- The canonical adjustment uses a single degenerate one-cochain. -/
def adjustment (A : CosimplicialObject GrpCat.{u}) (x : A.obj ⦋2⦌) : A.obj ⦋1⦌ :=
  A.δ 0 (A.σ 0 (A.σ 0 x))⁻¹

include h d in
theorem exists_normal_two (hx : Cycle A x) :
    ∃ y, Cycle A y ∧ NormalTwo A y ∧ Gauge A x y := by
  let c := adjustment A x
  let y := A.δ 0 c * A.δ 2 c * x * (A.δ 1 c)⁻¹
  have e : A.δ 0 c * A.δ 2 c * x = y * A.δ 1 c := (inv_mul_cancel_right _ _).symm
  have p := gauge_two_iff.mpr ⟨c,e⟩
  have hy := gauge_cycle h d hx p
  refine ⟨y,hy, (normalTwo_iff hy).mpr ((normal_gauge e).mpr ?_),p⟩
  have q : A.σ 0 c = (A.σ 0 (A.σ 0 x))⁻¹ :=
    ConcreteCategory.congr_hom (A.δ_comp_σ_self (n := 0) (i := 0)) _
  rw [q, map_inv, ← (degeneracies hx).1, inv_mul_cancel]

/-- Every class, including classes in the last pointed-set degree for n = 1,
has a normalized representative. -/
theorem representative_normal (z : Cohomology h d) :
    ∃ x : Cocycles A 2, NormalTwo A x.val ∧ classOf h d x = z := by
  obtain ⟨x,rfl⟩ := classOf_surjective h d z
  obtain ⟨y,hy,ny,e⟩ := exists_normal_two h d x.property
  exact ⟨⟨y,hy⟩,ny,((classOf_eq h d _ _).mpr e).symm⟩

end CatLib.Cosimplicial

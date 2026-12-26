/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 19:01:30 +08:00
-/
module

public import CatLib.GroupTheory.AbelianThirdCohomology
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import CatLib.GroupTheory.AbelianThreeCocycle.EilenbergMacLane

/-! # Eilenberg–Mac Lane trace without finiteness of the grading group

The kernel calculation from R606 applies to every abelian group with
arbitrary abelian coefficients. The free presentation proof of existence
uses divisibility of the coefficient group. The independent finite group
proof in `AbelianTraceSurjective` works with arbitrary coefficients.
-/

@[expose] public section
noncomputable section
namespace CatLib.AbelianThreeCocycle

variable {G A : Type*} [CommGroup G] [CommGroup A]

/-- The diagonal detects boundaries, even for an infinite grading group. -/
theorem exists_boundary_iff (v : cocycles G A) :
    (∃ j, boundary G A j = v) ↔ ∀ x, v.val.2 x x = 1 := by
  have h : Laws v.val.1 v.val.2 := v.property
  rw [← groupCohomology.exists_coboundary_iff_diag_eq_one
    (ω := v.val.1) (c := v.val.2) ⟨h.pentagon, h.hexagon_right, h.hexagon_left⟩]
  constructor
  · rintro ⟨j,rfl⟩
    exact ⟨j, fun x y z => by
      change associatorCoboundary j x y z = _
      simp only [associatorCoboundary, div_eq_mul_inv, mul_inv]
      ac_rfl, fun x y => div_eq_mul_inv _ _⟩
  · rintro ⟨j,hω,hc⟩
    refine ⟨j, Subtype.ext (Prod.ext ?_ ?_)⟩
    · funext x y z
      change associatorCoboundary j x y z = v.val.1 x y z
      rw [hω]
      simp only [associatorCoboundary, div_eq_mul_inv, mul_inv]
      ac_rfl
    · exact funext fun x => funext fun y => (div_eq_mul_inv _ _).trans (hc x y).symm

theorem exists_boundary (v : cocycles G A) (diag : ∀ x, v.val.2 x x = 1) :
    ∃ j, boundary G A j = v :=
  (exists_boundary_iff v).mpr diag

/-- A single cochain removes the associator and the braiding. -/
theorem exists_gauge_iff (v w : cocycles G A) :
    (∃ j, v = w * boundary G A j) ↔ ∀ x, v.val.2 x x = w.val.2 x x := by
  rw [← show (∀ x, (v / w).val.2 x x = 1) ↔ ∀ x, v.val.2 x x = w.val.2 x x from
    forall_congr' (fun _ => div_eq_one), ← exists_boundary_iff]
  refine exists_congr fun j => ⟨fun h => ?_, fun h => ?_⟩
  · rw [h, mul_comm, mul_div_cancel_right]
  · rw [h, mul_comm, div_mul_cancel]

theorem exists_associator_cochain (v : cocycles G A) (diag : ∀ x, v.val.2 x x = 1) :
    ∃ j : G → G → A, v.val.1 = associatorCoboundary j := by
  obtain ⟨j,rfl⟩ := exists_boundary v diag
  exact ⟨j,rfl⟩

theorem trace_injective : Function.Injective (trace G A) := by
  apply (injective_iff_map_eq_one _).mpr
  intro z hz
  induction z using QuotientGroup.induction_on with
  | H v =>
    apply (QuotientGroup.eq_one_iff v).mpr
    exact exists_boundary v (fun x => congrFun (congrArg Subtype.val hz) x)

theorem class_eq_iff_diagonal (v w : cocycles G A) :
    (QuotientGroup.mk v : Cohomology G A) = QuotientGroup.mk w ↔
      ∀ x, v.val.2 x x = w.val.2 x x :=
  ((trace_injective (G := G) (A := A)).eq_iff).symm.trans (Subtype.ext_iff.trans funext_iff)

variable (roots : ∀ (x : A) (n : ℕ), n ≠ 0 → ∃ y, y ^ n = x)

include roots in
theorem exists_cocycle_of_divisible (q : quadraticForms G A) :
    ∃ v : cocycles G A, ∀ x, v.val.2 x x = q.val x := by
  obtain ⟨ω,c,⟨p,h₁,h₂⟩,e⟩ :=
    groupCohomology.exists_isAbelianMulCocycle₃_diag_eq roots q.val q.property.1 q.property.2
  exact ⟨⟨(ω,c), show Laws ω c from ⟨p,h₁,h₂⟩⟩,e⟩

include roots in
theorem trace_surjective_of_divisible : Function.Surjective (trace G A) := by
  intro q
  obtain ⟨v,hv⟩ := exists_cocycle_of_divisible roots q
  exact ⟨QuotientGroup.mk v, Subtype.ext (funext hv)⟩

/-- The actual diagonal trace, with inverse provided by lifting the
quadratic form to a free presentation of the grading group. -/
def traceEquivOfDivisible (G : Type*) [CommGroup G]
    (roots : ∀ (x : A) (n : ℕ), n ≠ 0 → ∃ y, y ^ n = x) :
    Cohomology G A ≃* quadraticForms G A :=
  MulEquiv.ofBijective (trace G A) ⟨trace_injective, trace_surjective_of_divisible roots⟩

/-- The scalar version has no rank or characteristic restriction. -/
def traceEquivUnits (G k : Type*) [CommGroup G] [Field k] [IsAlgClosed k] :
    Cohomology G kˣ ≃* quadraticForms G kˣ :=
  traceEquivOfDivisible G fun x n hn => by
    obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (x : k) (Nat.pos_of_ne_zero hn)
    have nz : y ≠ 0 := fun h => x.ne_zero (by rw [← hy, h, zero_pow hn])
    exact ⟨Units.mk0 y nz, Units.ext (by simpa using hy)⟩

@[simp] theorem traceEquivUnits_mk {k : Type*} [Field k] [IsAlgClosed k]
    (v : cocycles G kˣ) (x : G) :
    (traceEquivUnits G k (QuotientGroup.mk v)).val x = v.val.2 x x := rfl

end CatLib.AbelianThreeCocycle

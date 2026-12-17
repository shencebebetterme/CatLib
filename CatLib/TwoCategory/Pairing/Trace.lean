/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:53:56 +08:00
-/
module

public import CatLib.TwoCategory.Pairing.Crossing
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-! # The surface–particle trace on the pointed skeleton

Johnson-Freyd and Reutter, *Minimal nondegenerate extensions*, §2.7,
equation (11), https://arxiv.org/abs/2105.15167. A surface labels one
component, a wire at the unit labels a particle. Take the two crossing
2-cells, whisker the composite by the inverse particle, and close it
with a cup and cap. The identity closure has value one in this model.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Pairing
open CategoryTheory
open scoped Bicategory
variable {A P : Type*} [AddCommGroup P]
local notation "B" => Surface A P

/-- Inverse particles are adjoint equivalences in the bicategory. -/
def particle (x : B) (p : P) : Bicategory.Equivalence x x :=
  Bicategory.Equivalence.mkOfAdjointifyCounit (f := loop x p) (g := loop x (-p))
    (identify (add_neg_cancel p).symm) (identify (neg_add_cancel p))

/-- Close a 2-cell on a particle using its inverse. The result is an
endomorphism of the identity 1-cell at the surface. -/
def close {x : B} {p : P} (a : loop x p ⟶ loop x p) : 𝟙 x ⟶ 𝟙 x :=
  (particle x p).unit.hom ≫ a ▷ loop x (-p) ≫ (particle x p).unit.inv

theorem close_coeff {x : B} {p : P} (a : loop x p ⟶ loop x p) :
    (close a).coeff = a.coeff := by
  change 1 * (a.coeff * 1) = a.coeff
  simp

/-- The normalizing denominator is one. -/
@[simp] theorem close_id (x : B) (p : P) : close (𝟙 (loop x p)) = 𝟙 (𝟙 x) :=
  Cell.ext (close_coeff _)

/-- Identify the endpoints of a crossing by the strict unit laws on
objects, then change wire labels along the corresponding unit laws. -/
def transport {x y z : B} {f g : y ⟶ z} (ey : y = x) (ez : z = x) (p : P)
    (hf : f.label = p) (hg : g.label = p) (a : f ⟶ g) : loop x p ⟶ loop x p := by
  subst y z
  exact (identify (g := loop x p) hf).inv ≫ a ≫ (identify (g := loop x p) hg).hom

@[simp] theorem transport_coeff {x y z : B} {f g : y ⟶ z} (ey : y = x) (ez : z = x) (p : P)
    (hf : f.label = p) (hg : g.label = p) (a : f ⟶ g) :
    (transport ey ez p hf hg a).coeff = a.coeff := by
  subst y z
  change 1 * (a.coeff * 1) = a.coeff
  simp

variable [AddCommGroup A] (χ : Table A P) (x : Surface A P) (p : P)

/-- Surface first, particle second. -/
def over : loop x p ⟶ loop x p :=
  transport (y := join (x,vacuum)) (z := join (vacuum,x))
    (Surface.ext (add_zero x.label)) (Surface.ext (zero_add x.label)) p
    (show 0 + p + 0 = p by simp) (show 0 + (p + 0) = p by simp)
    ((crossing χ).naturality (a := (x,vacuum)) (b := (x,vacuum))
      (𝟙 x, loop vacuum p)).hom

/-- Particle first, surface second. -/
def under : loop x p ⟶ loop x p :=
  transport (y := join (vacuum,x)) (z := join (x,vacuum))
    (Surface.ext (zero_add x.label)) (Surface.ext (add_zero x.label)) p
    (show p + 0 + 0 = p by simp) (show 0 + (0 + p) = p by simp)
    ((crossing χ).naturality (a := (vacuum,x)) (b := (vacuum,x))
      (loop vacuum p, 𝟙 x)).hom

theorem over_coeff : (over χ x p).coeff = χ x.label p := by
  unfold over
  erw [transport_coeff]
  rfl

theorem under_coeff : (under χ x p).coeff = 1 := by
  unfold under
  erw [transport_coeff]
  exact (χ 0).map_zero_eq_one

/-- Wind the particle once around the surface. -/
def winding : loop x p ⟶ loop x p := over χ x p ≫ under χ x p

theorem winding_coeff : (winding χ x p).coeff = χ x.label p :=
  (congrArg₂ (· * ·) (over_coeff χ x p) (under_coeff χ x p)).trans (mul_one _)

/-- The framed higher S-entry is the coefficient of a closed 2-cell.
The two indices have different types, even when both groups are finite. -/
def framedS (a : A) (p : P) : ℂ := (close (winding χ ⟨a⟩ p)).coeff

@[simp] theorem framedS_eq (a : A) (p : P) : framedS χ a p = χ a p :=
  (close_coeff _).trans (winding_coeff χ ⟨a⟩ p)

/-- Transparency to one particle means equality of the actual full
braid with the identity 2-cell. -/
theorem winding_eq_id_iff :
    winding χ x p = 𝟙 (loop x p) ↔ χ x.label p = 1 :=
  ⟨fun h => (winding_coeff χ x p).symm.trans (congrArg Cell.coeff h),
    fun h => Cell.ext ((winding_coeff χ x p).trans h)⟩

theorem surface_transparent_iff :
    (∀ q, winding χ x q = 𝟙 (loop x q)) ↔ x.label ∈ χ.ker := by
  simp only [winding_eq_id_iff, mem_kernel]

theorem particle_transparent_iff :
    (∀ y : B, winding χ y p = 𝟙 (loop y p)) ↔ p ∈ (transpose χ).ker := by
  simp only [winding_eq_id_iff, mem_kernel, transpose_apply]
  exact ⟨fun h a => h ⟨a⟩, fun h y => h y.label⟩

end CatLib.TwoCategory.Pairing

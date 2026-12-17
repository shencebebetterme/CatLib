/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 01:40:30 +08:00
-/
module

public import CatLib.GroupTheory.AbelianThreeCocycle

/-! # Third abelian cohomology and its trace homomorphism

In EGNO (8.11), a change of associator by δj has braiding component
j(y,x)/j(x,y). Substitution in the hexagons fixes this sign. The other
ratio in the printed (8.12) is incompatible with the printed δj.
-/

@[expose] public section
namespace CatLib.AbelianThreeCocycle

variable {G A : Type*} [CommGroup G] [CommGroup A]

/-- The boundary of an arbitrary two-cochain, in the convention of the pentagon. -/
def boundary (G A : Type*) [CommGroup G] [CommGroup A] : (G → G → A) →* cocycles G A where
  toFun j := ⟨(associatorCoboundary j, fun x y => j y x / j x y), by
    refine ⟨associatorCoboundary_isCocycle j, fun x y z => ?_, fun x y z => ?_⟩ <;>
      apply Additive.ofMul.injective <;>
      simp only [associatorCoboundary, ofMul_mul, ofMul_div, ofMul_inv, mul_comm y x, mul_comm z x,
        mul_comm z y] <;> abel⟩
  map_one' := by apply Subtype.ext; ext <;> simp [associatorCoboundary]
  map_mul' j l := by
    apply Subtype.ext
    ext <;> simp [associatorCoboundary, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]

/-- The abelian cohomology of (8.4.7) is the quotient by actual boundaries. -/
abbrev Cohomology (G A : Type*) [CommGroup G] [CommGroup A] :=
  (cocycles G A) ⧸ (boundary G A).range

/-- Polarization with arbitrary abelian coefficients. -/
def polar (q : G → A) (x y : G) := q (x*y) / (q x * q y)

/-- Multiplicative quadratic forms as a subgroup of all functions. -/
def quadraticForms (G A : Type*) [CommGroup G] [CommGroup A] : Subgroup (G → A) where
  carrier := {q | (∀ x, q x⁻¹ = q x) ∧ ∀ x y z, polar q (x*y) z = polar q x z * polar q y z}
  one_mem' := ⟨fun _ => rfl, by simp [polar]⟩
  mul_mem' {p q} hp hq := by
    refine ⟨fun x => congrArg₂ (· * ·) (hp.1 x) (hq.1 x), fun x y z => ?_⟩
    have e a b : polar (p*q) a b = polar p a b * polar q a b := by
      simp [polar, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
    rw [e, e, e, hp.2, hq.2]; ac_rfl
  inv_mem' {p} hp := by
    refine ⟨fun x => congrArg Inv.inv (hp.1 x), fun x y z => ?_⟩
    have e a b : polar p⁻¹ a b = (polar p a b)⁻¹ := by
      simp [polar, div_eq_mul_inv, mul_comm]
    rw [e, e, e, hp.2, mul_inv]

/-- The diagonal trace is a homomorphism on cocycles. -/
def diagonal (G A : Type*) [CommGroup G] [CommGroup A] : cocycles G A →* quadraticForms G A where
  toFun v := ⟨fun x => v.val.2 x x, by
    have h : Laws v.val.1 v.val.2 := v.property
    refine ⟨diagonal_inv h, fun x y z => ?_⟩
    have e a b : polar (fun t => v.val.2 t t) a b = v.val.2 a b * v.val.2 b a := by
      rw [polar, diagonal_mul h, mul_div_cancel_left]
    rw [e, e, e, monodromy_mul h]⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- EGNO 8.4.9's canonical map from abelian cohomology to quadratic forms. -/
def trace (G A : Type*) [CommGroup G] [CommGroup A] : Cohomology G A →* quadraticForms G A :=
  QuotientGroup.lift _ (diagonal G A) (by
    rintro _ ⟨j, rfl⟩
    apply Subtype.ext
    funext x
    change j x x / j x x = 1
    simp)

@[simp] theorem trace_mk (v : cocycles G A) (g : G) :
    ((trace G A (QuotientGroup.mk v)).val g) = v.val.2 g g := rfl

/-- Every bicharacter yields a cocycle with trivial associator, whose
trace is its diagonal. -/
def ofBicharacter (b : G →* G →* A) : cocycles G A :=
  ⟨(1, fun x y => b x y), ⟨by intro a c d e; simp,
    fun x y z => by simp [mul_comm], fun x y z => by simp⟩⟩

@[simp] theorem trace_ofBicharacter (b : G →* G →* A) (x : G) :
    (trace G A (QuotientGroup.mk (ofBicharacter b))).val x = b x x := rfl

end CatLib.AbelianThreeCocycle

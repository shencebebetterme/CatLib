/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 01:37:23 +08:00
-/
module

public import CatLib.GroupTheory.AssociatorCoboundary
public import CatLib.GroupTheory.PreMetricForm
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Algebra.Group.TypeTags.Basic

/-! # Abelian three-cocycles and the diagonal trace

The pentagon and two hexagons use the multiplicative, unnormalized
conventions of EGNO (8.11). The diagonal polarizes to the product of the
two crossings. These identities work for arbitrary abelian coefficient
and grading groups.
-/

@[expose] public section
namespace CatLib
namespace AbelianThreeCocycle

variable {G A : Type*} [CommGroup G] [CommGroup A]

/-- The three equations (8.11) on an associator and a braiding. -/
structure Laws (ω : G → G → G → A) (c : G → G → A) : Prop where
  pentagon : IsAssociatorCocycle ω
  hexagon_right (x y z : G) :
    ω y z x * c x (y*z) * ω x y z = c x z * ω y x z * c x y
  hexagon_left (x y z : G) :
    (ω z x y)⁻¹ * c (x*y) z * (ω x y z)⁻¹ = c x z * (ω x z y)⁻¹ * c y z

variable (G A) in
/-- The group of abelian three-cocycles, with pointwise group operations. -/
def cocycles : Subgroup ((G → G → G → A) × (G → G → A)) where
  carrier := {p | Laws p.1 p.2}
  one_mem' := ⟨by intro a b c d; simp, by intros; simp, by intros; simp⟩
  mul_mem' {p q} h l := by
    change Laws p.1 p.2 at h
    change Laws q.1 q.2 at l
    refine ⟨fun x y z t => ?_, fun x y z => ?_, fun x y z => ?_⟩
    · simpa only [Prod.fst_mul, Pi.mul_apply, mul_mul_mul_comm, mul_assoc, mul_left_comm, mul_comm]
        using congrArg₂ (· * ·) (h.pentagon x y z t) (l.pentagon x y z t)
    · simpa only [Prod.fst_mul, Prod.snd_mul, Pi.mul_apply, mul_assoc, mul_left_comm, mul_comm]
        using congrArg₂ (· * ·) (h.hexagon_right x y z) (l.hexagon_right x y z)
    · simpa only [Prod.fst_mul, Prod.snd_mul, Pi.mul_apply, mul_inv, mul_assoc, mul_left_comm, mul_comm]
        using congrArg₂ (· * ·) (h.hexagon_left x y z) (l.hexagon_left x y z)
  inv_mem' {p} h := by
    change Laws p.1 p.2 at h
    refine ⟨fun x y z t => ?_, fun x y z => ?_, fun x y z => ?_⟩
    · simpa only [Prod.fst_inv, Pi.inv_apply, mul_inv] using congrArg Inv.inv (h.pentagon x y z t)
    · simpa only [Prod.fst_inv, Prod.snd_inv, Pi.inv_apply, mul_inv] using congrArg Inv.inv (h.hexagon_right x y z)
    · simpa only [Prod.fst_inv, Prod.snd_inv, Pi.inv_apply, mul_inv] using congrArg Inv.inv (h.hexagon_left x y z)

variable {ω : G → G → G → A} {c : G → G → A} (h : Laws ω c)
include h

/-- The scalar of the double crossing is multiplicative. -/
theorem monodromy_mul (x y z : G) :
    c (x*y) z * c z (x*y) = (c x z * c z x) * (c y z * c z y) := by
  have a := h.hexagon_left x y z
  have b := h.hexagon_right z x y
  apply Additive.ofMul.injective
  replace a := congrArg Additive.ofMul a
  replace b := congrArg Additive.ofMul b
  simp only [ofMul_mul, ofMul_inv] at a b ⊢
  linear_combination (norm := abel) a + b

/-- The diagonal of the braiding polarizes to its monodromy. -/
theorem diagonal_mul (x y : G) :
    c (x*y) (x*y) = c x x * c y y * (c x y * c y x) := by
  have a := h.hexagon_left x y (x*y)
  have b := h.hexagon_right x x y
  have d := h.hexagon_right y x y
  have p := h.pentagon x y x y
  rw [mul_comm y x] at p
  replace d := congrArg Additive.ofMul d
  replace p := congrArg Additive.ofMul p
  simp only [ofMul_mul] at d p
  apply Additive.ofMul.injective
  replace a := congrArg Additive.ofMul a
  replace b := congrArg Additive.ofMul b
  simp only [ofMul_mul, ofMul_inv] at a b ⊢
  linear_combination (norm := abel) a + b + d + p

theorem diagonal_one : c 1 1 = 1 := by
  have m := monodromy_mul h (1 : G) 1 1
  simp only [one_mul] at m
  have b : c 1 1 * c 1 1 = 1 := by simpa using m.symm
  simpa only [one_mul, b, mul_one] using diagonal_mul h (1 : G) 1

/-- Self-braiding is invariant under inversion, including in the
unnormalized convention for the associator. -/
theorem diagonal_inv (x : G) : c x⁻¹ x⁻¹ = c x x := by
  let m a b := c a b * c b a
  have mult a b z : m (a*b) z = m a z * m b z := monodromy_mul h a b z
  have trivial (a : G) : m 1 a = 1 := by
    have e := mult 1 1 a
    rw [one_mul] at e
    simpa using e.symm
  have inv := mult x x⁻¹ x
  rw [mul_inv_cancel, trivial] at inv
  have eq := diagonal_mul h x⁻¹ x
  rw [inv_mul_cancel, diagonal_one h] at eq
  change 1 = c x x * c x x * (c x⁻¹ x * c x x⁻¹) at inv
  apply Additive.ofMul.injective
  replace inv := congrArg Additive.ofMul inv
  replace eq := congrArg Additive.ofMul eq
  simp only [ofMul_mul, ofMul_one] at eq inv
  linear_combination (norm := abel) inv - eq

/-- The pre-metric form attached to an abelian three-cocycle (EGNO 8.4.2,
in the skeletal formulation 8.4.5). -/
def Laws.preMetricForm {k : Type*} [Field k] [Finite G]
    {ω : G → G → G → kˣ} {c : G → G → kˣ} (l : Laws ω c) : PreMetricForm k G where
  q x := c x x
  inv := diagonal_inv l
  polar_mul x y z := by
    have polar a b : polarization (fun v => c v v) a b = c a b * c b a := by
      rw [polarization, diagonal_mul l, mul_div_cancel_left]
    rw [polar, polar, polar, monodromy_mul l]

end AbelianThreeCocycle
end CatLib

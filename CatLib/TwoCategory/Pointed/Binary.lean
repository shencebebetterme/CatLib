/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:45:40 +08:00
-/
module

public import CatLib.TwoCategory.Pointed.Transgression
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-! # Binary cup products and a nontrivial Klein four twist

Take the sign of the fourfold cup product of degree-one characters.
On `C₂ × C₂` we take `a ∪ b ∪ b ∪ b`. Evaluation on involutions detects
the transgressed classes, without a table of group cohomology.
-/

@[expose] public section
namespace CatLib.TwoCategory.Pointed

/-- A normalized three-coboundary evaluates to one on an involution
repeated three times. No normalization of the gauge itself is assumed. -/
theorem involution_test {G A : Type*} [Group G] [CommGroup A]
    {ω : G → G → G → A} (n : IsNormalizedAssociator ω) (x : G) (e : x*x = 1)
    {j : G → G → A} (p : IsAssociatorGauge ω (fun _ _ _ => 1) j) :
    ω x x x = 1 := by
  have u := p x 1 x
  rw [n.middle, one_mul, associatorCoboundary, one_mul, mul_one, eq_div_iff_mul_eq', one_mul,
    mul_comm (j 1 x), mul_left_cancel_iff] at u
  rw [p, one_mul, associatorCoboundary, e, u, mul_comm (j x x), div_self']

universe u

theorem detect_three {G A : Type u} [Group G] [CommGroup A]
    {ω : G → G → G → A} (h : IsAssociatorCocycle ω) (n : IsNormalizedAssociator ω)
    (x : G) (e : x*x = 1) (v : ω x x x ≠ 1) : h.cohomologyClass ≠ 0 := by
  have one : IsAssociatorCocycle (fun _ _ _ : G => (1 : A)) := by intro a b c d; simp
  intro z
  obtain ⟨_, p⟩ := (h.cohomologyClass_eq_iff one).mp (z.trans (cohomologyClass_one one).symm)
  exact v (involution_test n x e p)

abbrev Bit := Multiplicative (ZMod 2)
abbrev Klein := Bit × Bit

namespace Binary
variable (k : Type*) [Field k]

/-- The sign character of the additive group of the binary field. -/
def sign (a : ZMod 2) : kˣ := if a = 0 then 1 else -1

theorem sign_add (a b : ZMod 2) : sign k (a+b) = sign k a * sign k b := by
  have cases : ∀ i : ZMod 2, i = 0 ∨ i = 1 := by decide
  rcases cases a with rfl | rfl <;> rcases cases b with rfl | rfl <;>
    simp [sign, show (1 : ZMod 2) + 1 = 0 by decide]

variable {G : Type*} [Group G] (p q r s : G →* Bit)

/-- Four independent bits on a group give a scalar four-cochain. -/
def cup (a b c d : G) :=
  sign k ((p a).toAdd * (q b).toAdd * (r c).toAdd * (s d).toAdd)

theorem cup_cocycle : IsFourCocycle (cup k p q r s) := by
  intro a b c d e
  simp only [cup, ← sign_add, map_mul, toAdd_mul]
  congr 1
  ring

theorem cup_normalized : Normalized (cup k p q r s) := by
  constructor <;> intros <;> simp [cup, sign]

/-- The first bit of `a` and the second bits of `b,c,d` select the sign. -/
abbrev twist := cup k (MonoidHom.fst Bit Bit) (MonoidHom.snd Bit Bit)
  (MonoidHom.snd Bit Bit) (MonoidHom.snd Bit Bit)

theorem cocycle : IsFourCocycle (twist k) := cup_cocycle k _ _ _ _
theorem normalized : Normalized (twist k) := cup_normalized k _ _ _ _

def e₁ : Klein := (.ofAdd 1, 1)
def e₂ : Klein := (1, .ofAdd 1)

/-- The detecting loop for each nonzero flux. -/
def witness (g : Klein) : Stab g :=
  ⟨if g.1 = 1 then e₁ * e₂ else e₂, Subgroup.mem_centralizer_singleton_iff.mpr (mul_comm ..)⟩

theorem square (g : Klein) : witness g * witness g = 1 :=
  Subtype.ext ((by decide : ∀ x : Klein, x*x = 1) _)

theorem nontrivial_flux (g : Klein) (e : g ≠ 1) :
    transgress (twist k) g (witness g) (witness g) (witness g) = -1 := by
  have cases : ∀ x : Klein, x = 1 ∨ x = e₁ ∨ x = e₂ ∨ x = e₁ * e₂ := by decide
  rcases (cases g).resolve_left e with rfl | rfl | rfl <;>
    rw [transgress_apply] <;>
    simp [twist, cup, sign, witness, e₁, e₂, Prod.mk_mul_mk]

section Obstruction
variable (F : Type) [Field F] [CharZero F]

theorem class_ne_zero (g : Klein) (e : g ≠ 1) :
    (transgress_cocycle (cocycle F) g).cohomologyClass ≠ 0 := by
  apply detect_three _ (transgress_normalized (normalized F) g) (witness g) (square g)
  rw [nontrivial_flux F g e]
  intro h
  have h' : (-1 : F) = 1 := congrArg Units.val h
  have : (2 : F) = 0 := by
    rw [show (2 : F) = 1 + 1 by ring]
    exact neg_eq_iff_add_eq_zero.mp h'
  exact two_ne_zero this

/-- Nontriviality in fourth group cohomology with field-unit coefficients. -/
theorem twist_nontrivial : (cocycle F).cohomologyClass ≠ 0 :=
  fun h => class_ne_zero F e₁ (by decide) (transgress_zero _ h _)

end Obstruction
end Binary
end CatLib.TwoCategory.Pointed

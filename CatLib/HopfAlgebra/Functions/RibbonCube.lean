/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:41:08 +08:00
-/
module

public import CatLib.HopfAlgebra.Functions.Bicharacter
public import CatLib.HopfAlgebra.Functions.PointAutomorphism
public import Mathlib.Data.ZMod.Basic

/-! # Two ribbon elements on functions on the binary cube

The alternating form on the first two coordinates has radical the third
axis. The first and third coordinate characters respond differently to
that radical. Swapping the coordinates preserves the braiding only after
a nontrivial change of tensorator.
-/

@[expose] public section
noncomputable section
namespace CatLib.RibbonCube
open FiniteFunctions TensorLeg
open scoped TensorProduct CatLib.FiniteFunctions
set_option backward.isDefEq.respectTransparency false
variable (k : Type*) [Field k]

abbrev Bit := Multiplicative (ZMod 2)
abbrev G := Bit × Bit × Bit

/-- Swapping the first and third coordinates. -/
def swap : G ≃* G where
  toFun x := (x.2.2, x.2.1, x.1)
  invFun x := (x.2.2, x.2.1, x.1)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

def sign (a : ZMod 2) : kˣ := if a = 0 then 1 else -1

@[simp] theorem sign_zero : sign k 0 = 1 := by simp [sign]
@[simp] theorem sign_one : sign k 1 = -1 := by simp [sign]

theorem sign_add (a b : ZMod 2) : sign k (a + b) = sign k a * sign k b := by
  have h : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
  rcases h a with rfl | rfl <;> rcases h b with rfl | rfl <;>
    simp [show (1 + 1 : ZMod 2) = 0 by decide]

/-- Lift a binary bilinear form to a bicharacter over k. -/
def ofForm (p : G → G → ZMod 2)
    (hl : ∀ x y z, p (x * y) z = p x z + p y z)
    (hr : ∀ x y z, p x (y * z) = p x y + p x z) : G →* G →* kˣ :=
  MonoidHom.mk' (fun x => MonoidHom.mk' (fun y => sign k (p x y)) (by
    intro y z
    rw [hr, sign_add])) (by
      intro x y
      exact MonoidHom.ext fun z => (congrArg (sign k) (hl x y z)).trans (sign_add k _ _))

def B (x y : G) : ZMod 2 := x.1.toAdd * y.2.1.toAdd + x.2.1.toAdd * y.1.toAdd

def J (x y : G) : ZMod 2 := (x.1.toAdd + x.2.2.toAdd) * y.2.1.toAdd

/-- The sign of the alternating form on the first two coordinates. -/
def braidingForm : G →* G →* kˣ :=
  ofForm k B (by intros; simp only [B, Prod.fst_mul, Prod.snd_mul, toAdd_mul]; ring)
    (by intros; simp only [B, Prod.fst_mul, Prod.snd_mul, toAdd_mul]; ring)

/-- A two-cocycle exhibiting the change of braiding under `swap`. -/
def tensorForm : G →* G →* kˣ :=
  ofForm k J (by intros; simp only [J, Prod.fst_mul, Prod.snd_mul, toAdd_mul]; ring)
    (by intros; simp only [J, Prod.fst_mul, Prod.snd_mul, toAdd_mul]; ring)

theorem skew (x y : G) : braidingForm k y x * braidingForm k x y = 1 := by
  change sign k (B y x) * sign k (B x y) = 1
  have h : B y x = B x y := by unfold B; ring
  rw [h, ← sign_add, show ∀ a : ZMod 2, a + a = 0 by decide, sign_zero]

theorem gauge_identity (x y : G) :
    braidingForm k x y * tensorForm k x y =
      tensorForm k y x * braidingForm k (swap x) (swap y) := by
  change sign k (B x y) * sign k (J x y) = sign k (J y x) * sign k (B (swap x) (swap y))
  rw [← sign_add, ← sign_add]
  apply congrArg
  have h : ∀ a : ZMod 2, a + a = 0 := by decide
  calc
    _ = (x.1.toAdd * y.2.1.toAdd + x.1.toAdd * y.2.1.toAdd) +
        (x.2.1.toAdd * y.1.toAdd + x.2.2.toAdd * y.2.1.toAdd) := by unfold B J; ring
    _ = (y.2.2.toAdd * x.2.1.toAdd + y.2.2.toAdd * x.2.1.toAdd) +
        (x.2.1.toAdd * y.1.toAdd + x.2.2.toAdd * y.2.1.toAdd) := by rw [h, h]
    _ = _ := by
      change _ = J y x + (x.2.2.toAdd * y.2.1.toAdd + x.2.1.toAdd * y.2.2.toAdd)
      unfold J
      ring

/-- The first coordinate character. -/
def coord₁ : G →* kˣ :=
  MonoidHom.mk' (fun x : G => sign k x.1.toAdd) fun _ _ => sign_add k _ _

/-- The third coordinate character. -/
def coord₃ : G →* kˣ := (coord₁ k).comp swap.toMonoidHom

theorem inv_eq_self (x : G) : x⁻¹ = x := by
  have h : ∀ a : Bit, a⁻¹ = a := by decide
  exact Prod.ext (h _) (Prod.ext (h _) (h _))

abbrev q : QuasitriangularStructure k (G → k) := ofBicharacter (braidingForm k)

def first : (q k).RibbonElement :=
  characterRibbon _ (skew k) (coord₁ k) (by intro x; rw [inv_eq_self])

def third : (q k).RibbonElement :=
  characterRibbon _ (skew k) (coord₃ k) (by intro x; rw [inv_eq_self])

end CatLib.RibbonCube

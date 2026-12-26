/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Graded vector spaces in the matrix model: braidings given by signs, and super vector spaces,
the toric code and the three fermion category as pointed braided categories.
-/
public import CatLib.GroupTheory.AbelianThirdCohomology
public import CatLib.Models.GradedVec.Scalar.PushforwardBraided
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct

@[expose] public section
/-! # Abelian 3-cocycles from bicharacters and from forms with values in `ℤ/2` -/

universe u v

namespace CatLib.TensorCategory

namespace VecG

open groupCohomology

section Sign

variable (k : Type u) [CommRing k]

/-- The sign `(-1)^x` of an element `x` of `ℤ/2`, as a unit of `k`. -/
def zsign (x : ZMod 2) : kˣ := if x = 0 then 1 else -1

/-- The sign of `0` is `1`. -/
theorem zsign_zero : zsign k 0 = 1 := ite_eq_left rfl

/-- The sign of `1` is `-1`. -/
theorem zsign_one : zsign k 1 = -1 := ite_eq_right (by decide)

/-- The sign is multiplicative. -/
theorem zsign_add (x y : ZMod 2) : zsign k (x + y) = zsign k x * zsign k y := by
  have h : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases h x with rfl | rfl <;> rcases h y with rfl | rfl <;>
    simp [zsign_zero, zsign_one, show (1 : ZMod 2) + 1 = 0 from by decide]

variable {A : Type v} [AddCommGroup A]

/-- The abelian 3-cocycle on `Multiplicative A` of a biadditive form `B` with values in
`ℤ/2`: trivial first component and second component `(-1)^(B a b)`. -/
def signCocycle (B : A → A → ZMod 2) (hl : ∀ a b x, B (a + b) x = B a x + B b x)
    (hr : ∀ x a b, B x (a + b) = B x a + B x b) : AbelianThreeCocycle.cocycles (Multiplicative A) kˣ :=
  AbelianThreeCocycle.ofBicharacter (MonoidHom.mk'
    (fun a => MonoidHom.mk' (fun b => zsign k (B a.toAdd b.toAdd))
      (fun x y => by rw [toAdd_mul, hr, zsign_add]))
    (fun a b => MonoidHom.ext fun x => by
      simp only [MonoidHom.mk'_apply, MonoidHom.mul_apply, toAdd_mul, hl, zsign_add]))

variable {k}

/-- The double braiding scalars of the abelian 3-cocycle of a sign form `B` are the signs of
the symmetrized form. -/
theorem signCocycle_pairing (B : A → A → ZMod 2) (hl hr) (a b : Multiplicative A) :
    (signCocycle k B hl hr).1.2 a b * (signCocycle k B hl hr).1.2 b a =
      zsign k (B a.toAdd b.toAdd + B b.toAdd a.toAdd) := by
  rw [zsign_add]
  rfl

end Sign

end VecG

end CatLib.TensorCategory

/-! ## Pointed models of super vector spaces, the toric code and the three fermion category -/

open CategoryTheory MonoidalCategory

namespace CatLib.TensorCategory

namespace VecG

open groupCohomology

section Data

variable (k : Type u) [CommRing k]

/-- The abelian 3-cocycle of the model of super vector spaces: `ℤ/2` with trivial associator
and braiding `(-1)^(a b)`. -/
def sVecCocycle : AbelianThreeCocycle.cocycles (Multiplicative (ZMod 2)) kˣ :=
  signCocycle k (fun a b => a * b) (fun a b x => add_mul a b x) (fun x a b => mul_add x a b)

variable {k}

/-- The braiding scalars of the model of super vector spaces. -/
theorem sVecCocycle_braid (a b : Multiplicative (ZMod 2)) :
    (sVecCocycle k).1.2 a b = zsign k (a.toAdd * b.toAdd) := rfl

/-- The double braiding of the model of super vector spaces is trivial. -/
theorem sVecCocycle_pairing (a b : Multiplicative (ZMod 2)) :
    (sVecCocycle k).1.2 a b * (sVecCocycle k).1.2 b a = 1 := by
  rw [sVecCocycle, signCocycle_pairing, mul_comm b.toAdd, CharTwo.add_self_eq_zero, zsign_zero]

end Data

end VecG

end CatLib.TensorCategory

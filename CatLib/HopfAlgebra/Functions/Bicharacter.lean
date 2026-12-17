/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:37:31 +08:00
-/
module

public import CatLib.HopfAlgebra.Functions.TensorPoints
public import CatLib.HopfAlgebra.Quantum.TwistLegs
public import CatLib.HopfAlgebra.Quantum.QuantumGroup

/-! # Bicharacters, twists and ribbon elements of functions on a finite abelian group

Every bicharacter gives both an R-matrix and a normalized twist. If the
monodromy is trivial, each self-dual character gives a ribbon element.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteFunctions
open TensorProduct TensorLeg Classical
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
variable {k G : Type*} [Field k] [CommGroup G] [Finite G]
local notation "H" => G → k
local notation "T₂" => (G → k) ⊗[k] (G → k)
local notation "T₃" => (G → k) ⊗[k] ((G → k) ⊗[k] (G → k))
local notation "Δ" => Bialgebra.comulAlgHom k (G → k)

/-- The tensor corresponding to a function of two variables. -/
def functionTensor (f : G → G → k) : T₂ :=
  letI := Fintype.ofFinite G
  (Algebra.TensorProduct.piScalarRight k k H G).symm fun y x => f x y

omit [CommGroup G] in
@[simp] theorem eval₂_functionTensor (f : G → G → k) (x y : G) :
    eval₂ k x y (functionTensor f) = f x y := by
  let := Fintype.ofFinite G
  let e := Algebra.TensorProduct.piScalarRight k k H G
  have hp (t : T₂) : eval₂ k x y t = e t y x := by
    induction t using TensorProduct.inductionOn with
    | tmul a b => exact mul_comm (a x) (b y)
    | add a b ha hb => simp [ha, hb]
  rw [hp]
  exact congrFun (congrFun (e.apply_symm_apply (fun y x => f x y)) y) x

variable (b : G →* G →* kˣ)

/-- A bicharacter as a unit in the tensor square. -/
def bicharacterUnit : T₂ˣ where
  val := functionTensor fun x y => ↑(b x y)
  inv := functionTensor fun x y => ↑(b x y)⁻¹
  val_inv := by apply eval₂_ext; intro x y; simp
  inv_val := by apply eval₂_ext; intro x y; simp

@[simp] theorem eval₂_bicharacterUnit (x y : G) :
    eval₂ k x y (bicharacterUnit b).val = ↑(b x y) :=
  eval₂_functionTensor (k := k) (fun x y => ↑(b x y)) x y

theorem eval_counit_left (x : G) (t : T₂) :
    TensorProduct.lid k H ((Coalgebra.counit (R := k)).rTensor H t) x = eval₂ k 1 x t := by
  induction t using TensorProduct.inductionOn with
  | tmul a c => rfl
  | add _ _ ha hc => simp only [map_add, Pi.add_apply, ha, hc]

theorem eval_counit_right (x : G) (t : T₂) :
    TensorProduct.rid k H ((Coalgebra.counit (R := k)).lTensor H t) x = eval₂ k x 1 t := by
  induction t using TensorProduct.inductionOn with
  | tmul a c => exact mul_comm (c 1) (a x)
  | add _ _ ha hc => simp only [map_add, Pi.add_apply, ha, hc]

/-- Bilinearity implies the normalized two-cocycle identity. -/
theorem bicharacterTwist : IsBialgebraTwist k (bicharacterUnit b) where
  counit_left := by ext x; simp [eval_counit_left]
  counit_right := by ext x; simp [eval_counit_right]
  cocycle := by
    let J := (bicharacterUnit b).val
    change deltaLast (Δ) J * lastTwo J = (Algebra.TensorProduct.assoc k k k H H H)
      ((Coalgebra.comul (R := k)).rTensor H J * (J ⊗ₜ[k] (1 : H)))
    rw [map_mul, assoc_pair_one]
    change _ = deltaFirst (Δ) J * firstTwo J
    apply eval₃_ext
    intro x y z
    simp only [map_mul, eval₃_deltaLast, eval₃_deltaFirst, eval₃_lastTwo, eval₃_firstTwo,
      J, eval₂_bicharacterUnit, MonoidHom.mul_apply, Units.val_mul]
    ac_rfl

/-- The universal R-matrix for the grading braiding determined by `b`. -/
def ofBicharacter : QuasitriangularStructure k H where
  antipode_bijective := (functions_antipode_involutive k).bijective
  R := bicharacterUnit b
  delta_first := by
    apply eval₃_ext
    intro x y z
    simp [eval₃_deltaFirst, eval₃_outerTwo, eval₃_lastTwo]
  delta_last := by
    apply eval₃_ext
    intro x y z
    simp [eval₃_deltaLast, eval₃_outerTwo, eval₃_firstTwo, mul_comm]
  intertwines h := by
    rw [mul_comm _ (Coalgebra.comul h), mul_assoc, Units.mul_inv, mul_one]
    apply eval₂_ext
    intro x y
    rw [eval₂_flip]
    change eval₂ k y x ((Δ) h) = eval₂ k x y ((Δ) h)
    rw [eval₂_comul, eval₂_comul, mul_comm]

theorem triangular_of_skew (hb : ∀ x y, b y x * b x y = 1) :
    (ofBicharacter b).IsTriangular := by
  apply inv_eq_of_mul_eq_one_left
  apply Units.ext
  change Algebra.TensorProduct.comm k H H (bicharacterUnit b).val *
    (bicharacterUnit b).val = 1
  apply eval₂_ext
  intro x y
  rw [map_mul, eval₂_flip, eval₂_bicharacterUnit, eval₂_bicharacterUnit, map_one,
    ← Units.val_mul, hb, Units.val_one]

/-- A self-dual character gives a ribbon element for a triangular bicharacter. -/
def characterRibbon (hb : ∀ x y, b y x * b x y = 1)
    (u : G →* kˣ) (hu : ∀ x, u x⁻¹ = u x) : (ofBicharacter b).RibbonElement where
  v :=
    { val := fun x => ↑(u x)
      inv := fun x => ↑(u x)⁻¹
      val_inv := by ext; simp
      inv_val := by ext; simp }
  central _ := Commute.all _ _
  comul_eq := by
    have ht : (ofBicharacter b).R⁻¹ = (ofBicharacter b).flipped := triangular_of_skew b hb
    rw [← ht, inv_mul_cancel, inv_one, Units.val_one, mul_one]
    apply eval₂_ext
    intro x y
    change eval₂ k x y ((Δ) (fun x => ↑(u x))) = _
    rw [eval₂_comul, map_mul, eval₂_tmul]
    rfl
  antipode_eq := by ext x; exact congrArg Units.val (hu x)

end CatLib.FiniteFunctions

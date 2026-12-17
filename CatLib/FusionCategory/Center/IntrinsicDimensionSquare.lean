/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 05:52:57 +08:00
-/
module

public import CatLib.FusionCategory.Center.SphericalizationDescent
public import CatLib.TensorCategory.Equivariantization.CenterDimension
public import CatLib.FusionCategory.Dimension.MoritaCategorical

/-! # The intrinsic center square and Morita invariance of global dimension (EGNO 9.3.4 and 9.3.9) -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
attribute [local instance] CategoricalGroupAction.trivial centerRigid FusionCategory.center CanonicalCover.tensorAction
universe u v w
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {C : Type*} [Category* C] [FusionCategory k C]

/-- EGNO 9.3.4. The intrinsic categorical dimension of the Drinfeld center is the
square of the dimension of the fusion category over every algebraically closed field of characteristic zero. -/
theorem FusionCenter.center_dimension_square
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual _).obj i.rep)
    (t : ∀ i : SimpleClass (Center C), i.rep ≅ (doubleDual _).obj i.rep) :
    categoricalDimOfIso k t = (categoricalDimOfIso k s)^2 :=
  center_square_of_sphericalization k s t fun b => EquivariantObject.centerCategoricalDim_eq_card_sq_mul (k := k) (G := SphericalCover.CoverGroup.{u}) (C := C) t b

variable {A : Type*} [Category.{v} A] [FusionCategory k A] {B : Type*} [Category* B] [FusionCategory k B]

/-- EGNO 9.3.9. Categorical Morita equivalence preserves the intrinsic global
dimension, independently of the existence of a pivotal structure. -/
theorem AreCategoricallyMoritaEquivalent.categoricalDim
    (h : AreCategoricallyMoritaEquivalent.{w,v} k A B)
    (s : ∀ i : SimpleClass A, i.rep ≅ (doubleDual _).obj i.rep)
    (t : ∀ i : SimpleClass B, i.rep ≅ (doubleDual _).obj i.rep) :
    categoricalDimOfIso k s = categoricalDimOfIso k t := by
  let := SimpleClass.fintype k (Center A)
  let := SimpleClass.fintype k (Center B)
  exact h.categoricalDim_of_center_squares s t
    (center_dimension_square s (simpleDoubleDualIso k)) (center_dimension_square t (simpleDoubleDualIso k))

end CatLib

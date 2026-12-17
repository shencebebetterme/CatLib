/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:59:11 +08:00
-/
module

public import CatLib.TwoCategory.Pointed.Double
public import CatLib.Models.GradedVec.Twist.DoubleRibbon
public import CatLib.TwoCategory.TwoVect.BraidedAlgebra.Basic
public import CatLib.TwoCategory.TwoVect.ConnectedAlgebra.Identification
public import CatLib.TwoCategory.Local.Lagrangian
public import CatLib.TwoCategory.Local.Modularity

/-! # The braided 2Vect algebra of lines at a fixed flux

The center of the twisted centralizer category supplies a connected
braided algebra. Its multiplication has a separable adjunction in the
enveloping presentation. The modularity theorem for the twisted double
also identifies the local loops at the regular module with Vec.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Pointed.FluxAlgebra
open CategoryTheory MonoidalCategory FusionCenter TwoVect
set_option backward.isDefEq.respectTransparency false
open scoped Classical

variable {G : Type} [Group G] {π : G → G → G → G → ℂˣ} (h : IsFourCocycle π)
  (g : G) [Fintype (Stab g)]

local notation "D" => Center (coefficient h g)
attribute [local instance] centerRigid fusionCategory_center

/-- The flux center has its canonical modular ribbon. -/
theorem modular : (TwistedGradedVec.centerRibbon (transgress_cocycle h g)).IsModular ℂ :=
  TwistedGradedVec.centerRibbon_modular (transgress_cocycle h g)

attribute [local instance] Abelian.hasFiniteBiproducts FusionCategory.center
local instance braidedFusion : BraidedFusionCategory ℂ (D) :=
  BraidedFusionCategory.ofExisting ℂ (D)

/-- The algebra of central lines at flux `g`, with Deligne multiplication. -/
def algebra : AlgebraObject ℂ :=
  AlgebraObject.ofMultifusion ℂ (D)

/-- The algebra is connected, i.e. its unit 1-cell is simple. -/
theorem connected : (algebra h g).Connected :=
  (AlgebraObject.ofMultifusion_connected_iff ℂ (D)).mpr inferInstance

/-- The invertible 2-cell from multiplication to opposite multiplication
on the entire Deligne square, with both hexagon proofs. -/
def braiding : (algebra h g).Braiding :=
  AlgebraObject.ofMultifusionBraiding ℂ (D)

/-- Dual objects for the product reconstructed from the multiplication. -/
@[instance_reducible] def rigid : RigidCategory (algebra h g).toMonoidal.base.carrier :=
  AlgebraObject.ofMultifusionRigid ℂ (D)

/-- On an exterior pair, multiplication is the tensor of the two central lines. -/
def multiplication (X Y : D) :
    (algebra h g).algebra.mul.obj.obj
      ((deligne (TwoVect.ofMultifusion ℂ (D)) (TwoVect.ofMultifusion ℂ (D))).tensor.obj.obj (X,Y))
      ≅ (X ⊗ Y : D) :=
  AlgebraObject.ofMultifusionMul ℂ (D) X Y

/-- The identification of Deligne multiplication with the enveloping action. -/
def identification :=
  letI := rigid h g
  (algebra h g).envelopingIso

/-- The separable adjunction of multiplication in the presentation
identified by `identification`. It includes a bimodule section of the counit. -/
def separable :=
  letI := rigid h g
  (algebra h g).separableMultiplication

/-- The Drinfeld center at the chosen flux has trivial Müger center. -/
theorem nondegenerate : IsMugerNondegenerate (D) :=
  isMugerNondegenerate_center (C := coefficient h g) ℂ

/-- The regular local loop category is braided linearly equivalent to Vec. -/
def loopsVec :
    letI := BraidedModCat.regularSymmetric ℂ (D)
    LinearBraidedEquivalence ℂ (EndMonoidal (BraidedModCat.regular ℂ (D))) (FGModuleCat.{0} ℂ) :=
  BraidedModCat.loopsVec ℂ (D) (nondegenerate h g)

/-- The local module bicategory admits an underlying biequivalence to
2Vect precisely when it is connected. -/
theorem biequivalence_iff :
    Nonempty (Biequivalence (BraidedModCat.{0,1} ℂ (D)) (TwoVect.{0,1} ℂ)) ↔
      Connected (BraidedModCat.{0,1} ℂ (D)) :=
  ⟨fun ⟨e⟩ => connected_of_biequivalence_twoVect e,
    fun c => ⟨BraidedModCat.trivialization c (nondegenerate h g)⟩⟩

end CatLib.TwoCategory.Pointed.FluxAlgebra

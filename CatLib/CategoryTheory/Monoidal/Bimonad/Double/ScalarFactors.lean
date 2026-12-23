/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 18:33:20 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.ScalarCenter
public import CatLib.CategoryTheory.Monoidal.Duality.BiproductDuality

/-! # The four factors of the center coend -/

@[expose] public section
noncomputable section
namespace CatLib.HopfDouble.ScalarSum
open CategoryTheory MonoidalCategory Category Limits
open Bimonad MonadAlgebras Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false
variable {k : Type*} [CommRing k] {C : Type*} [Category* C]
  [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  {I : Type} [Finite I] {V : I → C} (s : ScalarGenerators k V) [HasFiniteBiproducts C]

open scoped Centralizer

def dualSum (U : I → C) : (⨁ U)ᘁ ≅ ⨁ fun i => (U i)ᘁ :=
  letI := Fintype.ofFinite I
  rightDualIso HasRightDual.exact (exactPairingBiproduct U (fun i => (U i)ᘁ))

def four (X Y : C) : (Xᘁ ⊗ Y ⊗ X)ᘁ ⊗ (𝟙_ C) ⊗ Y ≅ Xᘁ ⊗ Yᘁ ⊗ (Xᘁ : C)ᘁ ⊗ Y :=
  ((rightDualTensorIso _ _ ≪≫ (rightDualTensorIso Y X ▷ᵢ (Xᘁ : C)ᘁ) ≪≫ (α_ _ _ _)) ⊗ᵢ (λ_ Y)) ≪≫
    (α_ _ _ _) ≪≫ Xᘁ ◁ᵢ (α_ _ _ _)

def decomposition : (centerCoend s).obj.A ≅
    ⨁ fun i => ⨁ fun j => (V j)ᘁ ⊗ (V i)ᘁ ⊗ ((V j)ᘁ : C)ᘁ ⊗ V i := by
  change (⨁ fun i => (⨁ fun j => (V j)ᘁ ⊗ V i ⊗ V j)ᘁ ⊗ (𝟙_ C) ⊗ V i) ≅ _
  refine biproduct.mapIso (fun i => ?_)
  let U := fun j => (V j)ᘁ ⊗ V i ⊗ V j
  exact (dualSum U ▷ᵢ ((𝟙_ C) ⊗ V i)) ≪≫ rightDistributor _ _ ≪≫
    biproduct.mapIso (fun j => four (V j) (V i))

end CatLib.HopfDouble.ScalarSum

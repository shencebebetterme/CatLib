/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:23:52 +08:00
-/
import CatLib.Modular.WZW.RootBraiding

/-! # Naturality and divided powers at singular orders -/

open CatLib CatLib.WZW CatLib.QuantumGroup CatLib.QuantumGroup.Lusztig
open CategoryTheory MonoidalCategory
open scoped TensorProduct
noncomputable section

example (k : ℕ) (X Y : (DynkinType.A 1).WeightModules k) : X ⊗ Y ≅ Y ⊗ X :=
  DynkinType.crossingA1 k X Y

example (t : DynkinType) (k : ℕ) (i : Fin t.rank) (s : Half) (X Y : t.WeightModules k)
    (z : X.obj.V ⊗[ℂ] Y.obj.V) :
    t.rootSwap k i X Y ((FiniteModuleRep.tensor X.obj Y.obj).ρ
      (dp (t.quantumDatum k) s i (t.rootOrder k i)) z) =
    (FiniteModuleRep.tensor Y.obj X.obj).ρ (dp (t.quantumDatum k) s i (t.rootOrder k i))
      (t.rootSwap k i X Y z) :=
  t.rootSwap_dp k i X Y s _ z

private abbrev AOne := DynkinType.A 1
local instance (k : ℕ) : BraidedCategory (AOne.WeightModules k) :=
  DynkinType.braidingA1 k

example (k : ℕ) (X Y Z : AOne.WeightModules k) :
    (α_ X Y Z).hom ≫ (β_ X (Y ⊗ Z)).hom ≫ (α_ Y Z X).hom =
      ((β_ X Y).hom ▷ Z) ≫ (α_ Y X Z).hom ≫ (Y ◁ (β_ X Z).hom) :=
  BraidedCategory.hexagon_forward _ _ _

#print axioms DynkinType.rootSwap_forward
#print axioms DynkinType.rootSwap_reverse
#print axioms DynkinType.braidingA1
#print axioms DynkinType.rootSwap_dp
#print axioms DynkinType.rootCrossing_natural
#print axioms DynkinType.crossingA1

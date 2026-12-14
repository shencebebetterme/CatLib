import CatLib.Modular.WZW.RootCrossing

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

#print axioms DynkinType.rootSwap_dp
#print axioms DynkinType.rootCrossing_natural
#print axioms DynkinType.crossingA1

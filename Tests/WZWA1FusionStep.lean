import CatLib.Modular.WZW.A1FusionStep

open CatLib CatLib.WZW CategoryTheory MonoidalCategory Limits
open A1Step

example (k : ℕ) : Rule k := rule k

example : Nonempty (V 1 1 le_rfl ⊗ V 1 1 le_rfl ≅ V 1 0 (by decide)) :=
  (rule 1).wall (by decide)

example (n : ℕ) :
    Nonempty (V (n+1) 1 (by omega) ⊗ V (n+1) (n+1) le_rfl ≅ V (n+1) n (by omega)) :=
  (rule (n+1)).wall (by omega)

#print axioms QuantumGroup.Lusztig.WeightModule.split_pair
#print axioms QuantumGroup.Lusztig.RankOne.split
#print axioms wall_dimension
#print axioms DynkinType.projectedDrop
#print axioms A1Step.rule

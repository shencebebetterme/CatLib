import CatLib.Modular.NormalizedFusionChoices

open CategoryTheory CatLib CatLib.BraidedFusionTrace
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]

example (ψ φ : 𝟭 C ≅ doubleDual C) (Y Z W : C) [Simple Y] [Simple Z] [Simple W] :
    normalizedFusion k ψ Y Z W = normalizedFusion k φ Y Z W :=
  normalizedFusion_choice k ψ φ Y Z W

#print axioms normalizedFusion_choice

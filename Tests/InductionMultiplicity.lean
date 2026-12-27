/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:24:41 +08:00
-/
import CatLib.TensorCategory.Bimodule.Induction

/-! # Both descriptions of Morita equivalence preserve induced multiplicities -/

open CategoryTheory MonoidalCategory Limits CatLib
variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
  (k : Type*) [Field k] [Preadditive C] [MonoidalPreadditive C] [Linear k C] [MonoidalLinear k C]
  [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] {A B : Mon C}

example (P : Bimod A B) (Q : Bimod B A)
    (u : P.tensorBimod Q ≅ Bimod.regular A) (v : Q.tensorBimod P ≅ Bimod.regular B)
    (s t : Bool) (U V : C) :
    Bimod.inductionMultiplicity k s t A U V = Bimod.inductionMultiplicity k s t B U V :=
  Bimod.inductionMultiplicity_eq k ⟨P,Q,⟨u⟩,⟨v⟩⟩ s t U V

example (E : ModuleEquivalence C (RightModules A.X) (RightModules B.X))
    (s t : Bool) (U V : C) :
    Bimod.inductionMultiplicity k s t A U V = Bimod.inductionMultiplicity k s t B U V :=
  Bimod.inductionMultiplicity_eq k ((algebraMoritaEquivalent_iff A B).mpr ⟨E⟩) s t U V

#print axioms Bimod.tensorIsoOfCoequalizer
#print axioms Bimod.linearEquiv_shift_regular_hom
#print axioms Bimod.inductionMultiplicity_eq

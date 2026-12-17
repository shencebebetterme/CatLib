/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 00:36:58 +08:00
-/
import CatLib.TensorCategory.Module.RelativeDelignePairs

/-! Standalone client for extension across retracts and the balanced pair criterion. -/

noncomputable section
open CategoryTheory CatLib
variable {A B E : Type*} [Category* A] [Category* B] [Category* E]
  (J : A ⥤ B) (ff : J.FullyFaithful) (dense : ∀ X, ∃ a, Nonempty (Retract X (J.obj a)))

include ff dense in
example (G H : B ⥤ E) (α : J ⋙ G ⟶ J ⋙ H) :
    ∃! β : G ⟶ H, Functor.whiskerLeft J β = α :=
  RetractExtension.existsUnique_natTrans J ff dense α

include ff dense in
example [IsIdempotentComplete E] : (B ⥤ E) ≌ (A ⥤ E) :=
  RetractExtension.equivalence J ff dense E

section Linear
variable (k : Type*) [Field k] [Preadditive A] [Preadditive B] [Abelian E]
  [Linear k A] [Linear k B] [Linear k E] [J.Additive] [J.Linear k]

include ff dense in
example (F : A ⥤ E) [F.Additive] [F.Linear k] :
    ∃ G : B ⥤ E, G.Additive ∧ G.Linear k ∧ Nonempty (J ⋙ G ≅ F) :=
  ⟨RetractExtension.extend J ff dense F, inferInstance, inferInstance,
    ⟨RetractExtension.iso J ff dense F⟩⟩

end Linear

#print axioms RetractExtension.fullyFaithful
#print axioms RetractExtension.existsUnique_natTrans
#print axioms RetractExtension.equivalence
#print axioms RetractExtension.additive_of_restrict
#print axioms RetractExtension.linear_of_restrict
#print axioms BalancedBifunctor.PairMaps.iso
#print axioms RelativeDeligneTensorProduct.ofPairs
#print axioms RelativeDeligneTensorProduct.ofPairMaps

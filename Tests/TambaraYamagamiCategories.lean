/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 20:44:06 +08:00
-/
import CatLib.Models.TambaraYamagami.GradedRecognition
import CatLib.Models.TambaraYamagami.MarkedClassification

/-! Classification from the tensor multiplicities of an abstract category. -/

open CategoryTheory CatLib CatLib.TambaraYamagami

variable {A k : Type} [Fintype A] [DecidableEq A] [Field k]
    {C : Type*} [CategoryTheory.Category.{0} C] [FusionCategory k C]

example [AddGroup A] (e : Label A ≃ SimpleClass C) (s : IsSplit k C)
    (h : ∀ a b c, fusionMultiplicity k (e a).rep (e b).rep (e c).rep = fusion a b c)
    (x y : A) : x + y = y + x :=
  add_comm_of_fusion k e s h x y

example [AddCommGroup A] [IsAlgClosed k] (e : Label A ≃ SimpleClass C)
    (h : ∀ a b c, fusionMultiplicity k (e a).rep (e b).rep (e c).rep = fusion a b c) :
    ∃ (χ : A → A → kˣ) (τ : k) (_ : IsParameterPair χ τ)
      (E : C ≌ TambaraYamagami.Category χ τ), Nonempty E.functor.Monoidal ∧ E.functor.Linear k :=
  classification k e h

#print axioms CatLib.TambaraYamagami.add_comm_of_fusion
#print axioms CatLib.TambaraYamagami.classification_of_split
#print axioms CatLib.TambaraYamagami.classification
#print axioms CatLib.TambaraYamagami.equivalent_iff
#print axioms CatLib.TambaraYamagami.categoricalNormalForm
#print axioms CatLib.FusionMultiplicity.Rules.Presentation.reconstruct
#print axioms CatLib.nonempty_monoidal_of_associativity

#print axioms CatLib.TambaraYamagami.exists_labels_of_grading
#print axioms CatLib.TambaraYamagami.classification_of_grading
#print axioms CatLib.TambaraYamagami.nonempty_categorification_iff
#print axioms CatLib.TambaraYamagami.categorification_classification

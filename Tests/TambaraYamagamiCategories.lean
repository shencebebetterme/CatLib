/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 20:44:06 +08:00
-/
import CatLib.Models.TambaraYamagami.GradedRecognition
import CatLib.Models.TambaraYamagami.MarkedClassification
import CatLib.Models.TambaraYamagami.Relabel
import CatLib.Models.TambaraYamagami.Spherical

/-! Classification from the tensor multiplicities of an abstract category. -/

open CategoryTheory CatLib CatLib.TambaraYamagami

universe u v w
variable {A k : Type u} [Fintype A] [DecidableEq A] [Field k]
    {C : Type*} [CategoryTheory.Category.{u} C] [FusionCategory k C]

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
#print axioms CatLib.TambaraYamagami.classification_with_group
#print axioms CatLib.TambaraYamagami.nonempty_categorification_iff
#print axioms CatLib.TambaraYamagami.categorification_classification


section
open scoped Classical
open CatLib.TensorCategory CatLib.FusionCenter
variable [IsAlgClosed k] [CharZero k] {G : Type v} {H : Type w} [AddCommGroup G]
    [AddCommGroup H] [Fintype G] [Fintype H] (χ : G → G → kˣ) (ψ : H → H → kˣ)
    (τ σ : k) [IsParameterPair χ τ] [IsParameterPair ψ σ]

example {n : ℕ} [AddCommGroup A] (e : Fin n ≃ Label A) :
    Nonempty (Quotient (Categorification.modelSetoid.{u+1,u} (table_laws e).basedRingData k) ≃
      {φ : Multiplicative A ≃* (Multiplicative A →* kˣ) // ∀ x y, φ x y = φ y x} × ℤˣ) :=
  categorification_classification e

local notation "TY" => TambaraYamagami.Category
local notation "α" => reindexedPairing χ (ParameterIso.equiv (resizedParameterIso χ τ))
local notation "β" => reindexedPairing ψ (ParameterIso.equiv (resizedParameterIso ψ σ))

example (δ : k) (h : δ ^ 2 = Fintype.card G) :
    ∃ p : PivotalStructure (TY α τ), p.IsSpherical ∧
      (∀ a, pivotalDimension k p (line α τ (.grp a)) = 1) ∧
      pivotalDimension k p (line α τ .duality) = δ :=
  exists_spherical_dimension α τ (by simpa using h)

example {D E : Type*} [CategoryTheory.Category D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    [CategoryTheory.Category E] [Preadditive E] [Linear k E] [MonoidalCategory E]
    (p : IsTensorEquivalent k D (TY α τ)) (q : IsTensorEquivalent k E (TY β σ)) :
    IsTensorEquivalent k D E ↔ σ = τ ∧ ∃ e : G ≃+ H, ∀ x y, ψ (e x) (e y) = χ x y :=
  equivalent_of_presentations_iff (resizedParameterIso χ τ) (resizedParameterIso ψ σ) p q

#print axioms CatLib.TambaraYamagami.equivalent_of_presentations_iff
#print axioms CatLib.TambaraYamagami.exists_parity_grading
#print axioms CatLib.TambaraYamagami.exists_spherical_dimension

end

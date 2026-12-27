/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 20:38:25 +08:00
-/
module

public import CatLib.Models.TambaraYamagami.CategoricalNormalForm
public import CatLib.FusionCategory.FusionMultiplicity.Reconstruction
public import CatLib.Models.TambaraYamagami.EquivalenceCriterion

/-! # Tensor equivalence from the Tambara–Yamagami fusion rules

With tensor products identified on pairs of simples, transport the associator
of `C` to graded spaces. Its entries determine the parameter pair, and the
normalizing gauge corrects the binary comparison to a strong monoidal one.
-/

@[expose] public section

universe z
namespace CatLib.TambaraYamagami
open CategoryTheory FusionMultiplicity

variable {A k : Type z} [AddCommGroup A] [Fintype A] [DecidableEq A] [Field k]
    {C : Type*} [CategoryTheory.Category.{z} C] [FusionCategory k C]

/-- The associator of any tensor product with these fusion channels gives
a supported scalar pentagon with no zero rows. -/
theorem associativity_fusionSystem (D : (rules A).Associativity k) :
    IsFusionSystem D.symbol where
  supported a b c d x y hn := by simpa only [rules_allows] using D.supported hn
  row a b c d x hx hd := D.row ((rules_allows _ _ _ _).mpr hx) ((rules_allows _ _ _ _).mpr hd)
  pentagon a b c d e x p z t _ _ _ hz ht he :=
    (D.symbol_pentagon a b c d e x p z t ((rules_allows _ _ _ _).mpr hz)
      ((rules_allows _ _ _ _).mpr ht) ((rules_allows _ _ _ _).mpr he)).symm

/-- A presentation of the binary tensor product of `C` suffices to reconstruct
a parameter pair and a linear strong monoidal equivalence `C ≌ TY(A,χ,τ)`. -/
theorem reconstructWithObjects (P : (rules A).Presentation k C) :
    ∃ (χ : A → A → kˣ) (τ : k) (_ : IsParameterPair χ τ)
      (E : C ≌ Category χ τ), Nonempty E.functor.Monoidal ∧ E.functor.Linear k ∧
      ∀ X : Category χ τ, Nonempty (E.functor.obj (P.equivalence.functor.obj X) ≅ X) := by
  have hs := associativity_fusionSystem P.constraints
  obtain ⟨χ, τ, hp, eq⟩ := hs.normalForm
  refine ⟨χ, τ, hp, P.reconstructWithObjects (recoupling χ τ) hs.normalizingGauge ?_⟩
  intro a b c d x y
  rw [eq]
  rfl

/-- Forget the specified images of the objects in the reconstruction. -/
theorem reconstruct (P : (rules A).Presentation k C) :
    ∃ (χ : A → A → kˣ) (τ : k) (_ : IsParameterPair χ τ)
      (E : C ≌ Category χ τ), Nonempty E.functor.Monoidal ∧ E.functor.Linear k := by
  obtain ⟨χ,τ,p,E,m,l,_⟩ := reconstructWithObjects P
  exact ⟨χ,τ,p,E,m,l⟩

end CatLib.TambaraYamagami

/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Transport of the constraints of a multifusion category to a reference category with the same
fusion data.
-/
public import CatLib.FusionCategory.Deformation.FusionEquivalence
public import CatLib.FusionCategory.Deformation.Pullback
public import CatLib.TensorCategory.Functor.Equivalence.Properties

@[expose] public section
open CatLib
/-!
# Transport of constraints

A multifusion category with the fusion data of a reference category `C` is tensor equivalent
to `C` with other constraints on the same tensor product.
-/

namespace CatLib.TensorCategory.Ocneanu

open CategoryTheory MonoidalCategory

universe w v u

variable (k : Type w) [Field k] [IsAlgClosed k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [AdmitsMultifusion k C]
  {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [AdmitsMultifusion k D]

/-- **Transport of constraints.**  A multifusion category `D` with the fusion data of `C` is
tensor equivalent to `C` with other constraints on the same tensor product. -/
theorem exists_constraint_of_simpleClass_equiv (σ : SimpleClass C ≃ SimpleClass D)
    (hσ : ∀ a b c : SimpleClass C,
      fusionMultiplicity k (σ a).rep (σ b).rep (σ c).rep = fusionMultiplicity k a.rep b.rep c.rep)
    (hunit : ∀ a : SimpleClass C,
      Module.finrank k ((σ a).rep ⟶ 𝟙_ D) = Module.finrank k (a.rep ⟶ 𝟙_ C)) :
    ∃ x : Constraint C, IsTensorEquivalent k D (Twisted x) := by
  obtain ⟨F, hA, hL, hE, μ, hμ, ⟨ε⟩⟩ := exists_equivalence_of_simpleClass_equiv k σ hσ hunit
  obtain ⟨x, ⟨hM⟩⟩ := exists_constraint_of_fullyFaithful F μ hμ ε
  let F' : Twisted x ⥤ D := F
  have hA' : F'.Additive := hA
  have hL' : F'.Linear k := hL
  have hE' : F'.IsEquivalence := hE
  have hM' : F'.Monoidal := hM
  exact ⟨x, IsTensorEquivalent.symm ⟨F', hM', IsFaithfulExactLinear.of_isEquivalence (k := k) F', hE'⟩⟩

end CatLib.TensorCategory.Ocneanu

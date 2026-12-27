/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.Center.Factorization
public import CatLib.TensorCategory.CentralizerFunctor
public import CatLib.Models.GradedVec.Scalar.ToricCenter
public import CatLib.Models.GradedVec.Scalar.SuperLine
public import Mathlib.CategoryTheory.Bicategory.End
public import Mathlib.CategoryTheory.Monoidal.Bimod
public import Mathlib.CategoryTheory.Monoidal.CommMon_
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.CategoryTheory.Monoidal.Transport

@[expose] public section
attribute [local instance] CatLib.FusionCenter.centerRigid
/-! # Centralizers of images in a Drinfeld centre -/

universe w v v₁ v₂ u u₁ u₂

namespace CatLib.TensorCategory

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

section Lift

variable {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A] [BraidedCategory A]
  {M : Type u₂} [Category.{v₂} M] [MonoidalCategory M] [BraidedCategory M]

/-- A braided full embedding whose essential image is a monoidal class of objects is a braided
equivalence onto the full subcategory of that class. -/
theorem isBraidedEquivalent_fullSubcategory_of_essImage (k : Type*) [Field k] [Preadditive A]
    [Linear k A] [Preadditive M] [Linear k M] (F : A ⥤ M) [F.Braided] [F.Full] [F.Faithful]
    [F.Additive] [F.Linear k] (P : ObjectProperty M) [P.IsMonoidal] (h : F.essImage = P) :
    IsBraidedEquivalent k A P.FullSubcategory := by
  have hF : ∀ X, P (F.obj X) := fun X => h ▸ F.obj_mem_essImage X
  let _ : (P.lift F hF).Monoidal := liftMonoidal _ F hF
  let _ : (P.lift F hF).Braided :=
    { braided := fun X Y => P.ι.map_injective (by
        change μ F X Y ≫ F.map (β_ X Y).hom = (β_ (F.obj X) (F.obj Y)).hom ≫ μ F Y X
        exact Functor.Braided.braided X Y) }
  have : (P.lift F hF).Faithful :=
    ⟨fun {X Y} f g hfg => F.map_injective (congrArg (fun m => m.hom) hfg)⟩
  have : (P.lift F hF).Full :=
    ⟨fun {X Y} f => ⟨F.preimage f.hom, by ext; simp⟩⟩
  have : (P.lift F hF).EssSurj :=
    ⟨fun X => by
      have hX : F.essImage X.obj := by rw [h]; exact X.property
      obtain ⟨Y, ⟨e⟩⟩ := hX
      exact ⟨Y, ⟨P.isoMk e⟩⟩⟩
  have : (P.lift F hF).IsEquivalence := { }
  have : (P.lift F hF).Additive := ⟨fun {X Y f g} => by ext; simp; rfl⟩
  have : (P.lift F hF).Linear k := ⟨fun {X Y} f r => by ext; simp; rfl⟩
  exact ⟨P.lift F hF, inferInstance, IsFaithfulExactLinear.of_isEquivalence _, inferInstance⟩

end Lift

end CatLib.TensorCategory

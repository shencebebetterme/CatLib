/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from quantum-topology, Lemmas.TensorCat.PointedBraided.Classification.
-/
module
public import CatLib.FusionCategory.Pointed.Braided.Classification.Laws
public import CatLib.TensorCategory.SimpleGroup.Properties
public import CatLib.Models.GradedVec.Scalar.PointedSystem.Properties

@[expose] public section
open CatLib
/-! # Pointed braided fusion categories are skeletal models -/

universe w v u u₁

open CategoryTheory CategoryTheory.Limits MonoidalCategory groupCohomology PointedCenter

namespace CatLib.TensorCategory

namespace IsGroupOfSimples

variable {k : Type u₁} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [AdmitsFusion k C] {G : Type w} [CommGroup G]
  {x : G → C}

/-- A pointed braided fusion category over an algebraically closed field with group of simple
objects `G` has a braided equivalence to a skeletal model that takes `x g` to `δ_g`. -/
theorem exists_isBraidedEquivalence_to_vecG (hx : IsGroupOfSimples x) :
    ∃ (ζ : AbelianThreeCocycle.cocycles G kˣ) (F : C ⥤ VecG k (AbelianThreeCocycle.associator ζ))
      (_ : F.Braided), IsBraidedEquivalence k F ∧
        ∀ g, Nonempty (F.obj (x g) ≅ VecG.single k _ g) := by
  obtain ⟨ζ, F, hB, ⟨hT, hE⟩, hg⟩ := hx.exists_isBraidedEquivalence_vecG (k := k)
  let e := F.asEquivalence
  have : e.functor.Additive := hT.additive
  have : e.functor.Linear k := hT.linear
  let _ : e.functor.Braided := hB
  let _ := CatLib.inverseBraided e
  refine ⟨ζ, e.inverse, inferInstance, ⟨IsFaithfulExactLinear.of_isEquivalence _, inferInstance⟩,
    fun g => ⟨e.inverse.mapIso (hg g).some.symm ≪≫ (e.unitIso.app _).symm⟩⟩

end IsGroupOfSimples

end CatLib.TensorCategory

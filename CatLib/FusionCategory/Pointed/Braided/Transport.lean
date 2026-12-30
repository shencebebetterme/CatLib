/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.GroupTheory.AbelianThreeCocycle.Basic
public import CatLib.GroupTheory.AbelianTracePullback
public import CatLib.TensorCategory.UnitScalar
public import CatLib.TensorCategory.Functor.Equivalence.Laws
public import CatLib.TensorCategory.InvertibleSimple
public import CatLib.TensorCategory.SimpleFamily
public import CatLib.TensorCategory.SimpleGroup.Laws
public import CatLib.Models.GradedVec.Scalar.PushforwardBraided
public import CatLib.TensorCategory.BraidedEquivalence
public import Mathlib.FieldTheory.IsAlgClosed.Basic

@[expose] public section
/-! # Self-braiding scalars of pointed braided categories and their transport -/

universe w w' w'' v v₁ v₂ u u₁ u₂

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace CatLib.TensorCategory

namespace VecG

open groupCohomology

variable {k : Type u} [Field k] {H : Type w'} [CommGroup H] {G : Type w} [CommGroup G]

/-- Relabelling the degrees along an isomorphism of groups `e` is a braided equivalence from the
category of the pulled back abelian 3-cocycle, taking `δ_h` to `δ_{e h}`. -/
theorem exists_isBraidedEquivalence_comap (e : H ≃* G) (ζ : AbelianThreeCocycle.cocycles G kˣ) :
    ∃ (F : VecG k (AbelianThreeCocycle.associator (AbelianThreeCocycle.pull e.toMonoidHom ζ)) ⥤
        VecG k (AbelianThreeCocycle.associator ζ)) (_ : F.Braided),
      IsBraidedEquivalence k F ∧
        ∀ h, Nonempty (F.obj (single k _ h) ≅
          single k (AbelianThreeCocycle.associator ζ) (e h)) := by
  let φ : AbelianCocycleHom (AbelianThreeCocycle.pull e.toMonoidHom ζ) ζ :=
    { toMonoidHom := e.toMonoidHom
      map_cocycle := fun _ _ _ => rfl
      map_braid := fun _ _ => rfl }
  have := pushforward_full φ.toCocycleHom e.injective
  have : (pushforward φ.toCocycleHom).EssSurj :=
    ⟨fun X => (essImage_pushforward_iff φ.toCocycleHom X).2 fun i => e.surjective (X.deg i)⟩
  have : (pushforward φ.toCocycleHom).IsEquivalence := { }
  exact ⟨pushforward φ.toCocycleHom, pushforward_braided φ,
    ⟨IsFaithfulExactLinear.of_isEquivalence _, inferInstance⟩, fun h => ⟨Iso.refl _⟩⟩

end VecG

end CatLib.TensorCategory

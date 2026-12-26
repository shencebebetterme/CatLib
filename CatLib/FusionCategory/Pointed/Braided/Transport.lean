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

section Scalar

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C]

variable {D : Type u₁} [Category.{v₁} D] [Preadditive D] [Linear k D]
  [MonoidalCategory D] [BraidedCategory D]

/-- A braided linear functor preserves a scalar self-braiding. -/
theorem map_braiding_self_eq_smul (F : C ⥤ D) [F.Braided] [F.Additive] [F.Linear k] {X : C}
    {s : k} (h : (β_ X X).hom = s • 𝟙 (X ⊗ X)) :
    (β_ (F.obj X) (F.obj X)).hom = s • 𝟙 (F.obj X ⊗ F.obj X) := by
  have hb := Functor.LaxBraided.braided (F := F) X X
  rw [h, F.map_smul, F.map_id, Linear.comp_smul, Category.comp_id] at hb
  rw [← cancel_mono (Functor.LaxMonoidal.μ F X X), ← hb, Linear.smul_comp, Category.id_comp]

end Scalar

end CatLib.TensorCategory

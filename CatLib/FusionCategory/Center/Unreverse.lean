/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:18:39 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.CenterOppositeTransport
public import CatLib.FusionCategory.Center.BraidedInduction
public import CatLib.TensorCategory.Center.RegularFactorization

/-! # Removing tensor reversal from a central action

The comparison is natural in the tensor equivalence on the underlying
category. Reversing once more recovers the original central object.
-/

@[expose] public section
noncomputable section
namespace CatLib.CenterOpposite
open CategoryTheory MonoidalCategory MonoidalOpposite FusionCenter MonoidallyIsomorphic
open Functor.LaxMonoidal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4800
variable (C : Type*) [Category* C] [MonoidalCategory C]

/-- Invert half-braidings, removing tensor reversal on the underlying category. -/
def unreverse : Center Cᴹᵒᵖ ⥤ Center C :=
  functor Cᴹᵒᵖ ⋙ mapEquivalence (mopMopEquivalence C).functor

instance : (unreverse C).Monoidal := by unfold unreverse; infer_instance
instance : (unreverse C).IsEquivalence := by unfold unreverse; infer_instance

@[simp] theorem unreverse_obj (X : Center Cᴹᵒᵖ) : ((unreverse C).obj X).1 = X.1.unmop := rfl

@[instance_reducible] def unreverseBraided : letI := reverseBraiding (Center Cᴹᵒᵖ)
                                            (unreverse C).Braided := by
  letI := reverseBraiding (Center Cᴹᵒᵖ)
  letI := braided (C := Cᴹᵒᵖ)
  unfold unreverse
  infer_instance

section
variable [Preadditive C] [MonoidalPreadditive C] {k : Type*} [Field k]
    [Linear k C] [MonoidalLinear k C]

instance : (unreverse C).Additive where
  map_add := by intros; exact Center.ext _ _ rfl

instance : (unreverse C).Linear k where
  map_smul := by intros; exact Center.ext _ _ rfl
end

variable {C} {D : Type*} [Category* D] [MonoidalCategory D]

theorem unreverse_transport (e : C ≌ D) [e.functor.Monoidal] :
    MonoidallyIsomorphic ((unreverse C ⋙ mapEquivalence e.functor) ⋙ functor D)
      (mapEquivalence (reversedEquivalence e).functor) := by
  have t : MonoidallyIsomorphic
      (mapEquivalence (mopMopEquivalence C).functor ⋙ mapEquivalence e.functor)
      (mapEquivalence ((mopMopEquivalence C).functor ⋙ e.functor)) :=
    ⟨mapEquivalenceComp _ _, inferInstance⟩
  let H := ((reversedEquivalence (reversedEquivalence e)).trans (mopMopEquivalence D)).functor
  let i : ((mopMopEquivalence C).functor ⋙ e.functor) ≅ H := Iso.refl _
  let : i.hom.IsMonoidal := by
    refine ⟨?_,fun X Y => ?_⟩
    · change (ε e.functor ≫ e.functor.map (𝟙 _)) ≫ 𝟙 _ = 𝟙 _ ≫ ε e.functor
      simp
    · change (μ e.functor X.unmop.unmop Y.unmop.unmop ≫ e.functor.map (𝟙 _)) ≫ 𝟙 _ =
        (𝟙 _ ⊗ₘ 𝟙 _) ≫ 𝟙 _ ≫ μ e.functor X.unmop.unmop Y.unmop.unmop
      simp
  have a := t.trans (H := mapEquivalence H) ⟨mapEquivalenceIso i, inferInstance⟩
  exact (((assoc _ _ _).trans (a.whiskerLeft (functor Cᴹᵒᵖ))).whiskerRight (functor D)).trans
    (opposite_transport (reversedEquivalence e))

/-- Transport of the center by the identity tensor equivalence is
monoidally isomorphic to the identity. -/
theorem _root_.CatLib.FusionCenter.mapEquivalence_identity (A : Type*) [Category* A]
    [MonoidalCategory A] : MonoidallyIsomorphic (mapEquivalence (𝟭 A)) (𝟭 (Center A)) := by
  refine ⟨mapEquivalenceId, ⟨Center.ext _ _ ?_, fun X Y => Center.ext _ _ ?_⟩⟩
  · change (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _ = 𝟙 _
    simp
  · change (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ 𝟙 _
    simp

theorem unreverse_functor :
    MonoidallyIsomorphic (unreverse C ⋙ functor C) (𝟭 (Center Cᴹᵒᵖ)) := by
  have hi := ((mapEquivalence_identity C).whiskerLeft (unreverse C)).trans (MonoidallyIsomorphic.rightUnitor _)
  exact (hi.symm.whiskerRight (functor C)).trans
    ((unreverse_transport (CategoryTheory.Equivalence.refl : C ≌ C)).trans (mapEquivalence_identity Cᴹᵒᵖ))

/-- Reversal commutes with transport of a center along a tensor equivalence. -/
theorem unreverse_naturality (e : C ≌ D) [e.functor.Monoidal] :
    MonoidallyIsomorphic (mapEquivalence (reversedEquivalence e).functor ⋙ unreverse D)
      (unreverse C ⋙ mapEquivalence e.functor) := by
  apply MonoidallyIsomorphic.cancel (functor D)
  exact (assoc _ _ _).trans <| (unreverse_functor.whiskerLeft _).trans <|
    (MonoidallyIsomorphic.rightUnitor _).trans (unreverse_transport e).symm

end CatLib.CenterOpposite

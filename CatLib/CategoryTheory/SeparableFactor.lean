/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 13:39:08 +08:00
-/
module

public import CatLib.CategoryTheory.SeparableComparison

/-! # An equivalence criterion on free objects

Suppose a separable right adjoint factors through a second separable
functor. If the intermediate functor takes free objects to free objects
compatibly with the units, it is fully faithful and every object is a
retract of an image. This is useful when the two categories have different
concrete descriptions of the free objects.
-/

@[expose] public section
noncomputable section
namespace CatLib.FunctorSeparation

open CategoryTheory Category

variable {A B C : Type*} [Category* A] [Category* B] [Category* C]
    {L : A ⥤ B} (K : B ⥤ C) (U : C ⥤ A) (adj : L ⊣ K ⋙ U)
    (s : FunctorSeparation (K ⋙ U)) (t : FunctorSeparation U)
    (free : ∀ (X : A) (Y : C), Function.Bijective
      (fun f : K.obj (L.obj X) ⟶ Y => adj.unit.app X ≫ U.map f))

/-- Lift a morphism by precomposing with a free presentation and then
restricting to the canonical retract. -/
def factorFullyFaithful : K.FullyFaithful where
  preimage {X Y} f :=
    (s.sectionOfRight adj).app X ≫ (adj.homEquiv _ Y).symm (U.map f)
  map_preimage {X Y} f := by
    have h : K.map ((adj.homEquiv _ Y).symm (U.map f)) = K.map (adj.counit.app X) ≫ f := by
      apply (free _ _).injective
      change (adj.homEquiv _ Y) _ = _
      erw [Equiv.apply_symm_apply]
      dsimp
      erw [U.map_comp, ← assoc, show adj.unit.app _ ≫ U.map (K.map (adj.counit.app X)) =
        𝟙 _ from adj.right_triangle_components X, id_comp]
    have e : (s.sectionOfRight adj).app X ≫ adj.counit.app X = 𝟙 X :=
      NatTrans.congr_app (s.section_counit adj) X
    erw [K.map_comp, h, ← assoc, ← K.map_comp, e, K.map_id, id_comp]
  preimage_map {X Y} f := by
    have e : (s.sectionOfRight adj).app X ≫ adj.counit.app X = 𝟙 X :=
      NatTrans.congr_app (s.section_counit adj) X
    change _ ≫ (adj.homEquiv _ Y).symm ((K ⋙ U).map f) = _
    rw [adj.homEquiv_counit, adj.counit_naturality, ← assoc, e, id_comp]

include t free in
/-- Every object `Y` is a retract of `K(L(U Y))`. The retraction
corresponds to the identity under the free universal property. -/
theorem factor_retracts (Y : C) : ∃ X, Nonempty (Retract Y (K.obj X)) := by
  obtain ⟨r, hr⟩ := (free (U.obj Y) Y).surjective (𝟙 _)
  refine ⟨L.obj (U.obj Y), ⟨t.lift (adj.unit.app _), r, ?_⟩⟩
  erw [← t.post, show adj.unit.app _ ≫ U.map r = 𝟙 _ from hr, ← U.map_id, t.retract]

include s t free in
/-- The free-object criterion gives an equivalence as soon as projectors
split in the domain of `K`. -/
theorem factor_equivalence [IsIdempotentComplete B] : K.IsEquivalence :=
  equivalenceOfRetracts K (factorFullyFaithful K U adj s free) (factor_retracts K U adj t free)

end CatLib.FunctorSeparation

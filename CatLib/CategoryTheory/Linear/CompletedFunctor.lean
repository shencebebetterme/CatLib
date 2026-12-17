/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:14:27 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.AdditiveEnvelope
public import Mathlib.CategoryTheory.Idempotents.FunctorExtension

/-! # Full additive functors on sums and retracts

Fullness passes to matrices entry by entry and to idempotent summands
by projecting a lift on both sides. Conversely, a morphism killed before
completion still witnesses failure of faithfulness afterwards.
-/

@[expose] public section
noncomputable section
namespace CatLib.AdditiveEnvelope
open CategoryTheory Limits Idempotents
set_option backward.isDefEq.respectTransparency false

universe u v
section
variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
    (F : C ⥤ D) [F.Additive]

instance additiveExtension : ((functorExtension₂ C D).obj F).Additive where
  map_add {X Y} f g := by
    apply Karoubi.hom_ext
    change F.map (f.f + g.f) = F.map f.f + F.map g.f
    rw [F.map_add]

instance fullExtension [F.Full] : ((functorExtension₂ C D).obj F).Full where
  map_surjective {X Y} f := by
    obtain ⟨g,h⟩ := F.map_surjective (show F.obj X.X ⟶ F.obj Y.X from f.f)
    refine ⟨⟨X.p ≫ g ≫ Y.p, ?_⟩, Karoubi.hom_ext _ _ ?_⟩
    · simp only [Category.assoc, Y.idem, ← Category.assoc X.p X.p, X.idem]
    · change F.map (X.p ≫ g ≫ Y.p) = f.f
      rw [F.map_comp, F.map_comp, h]
      exact f.comm

end

variable {C D : Type u} [Category.{v} C] [Category.{v} D] [Preadditive C] [Preadditive D]
    (F : C ⥤ D) [F.Additive] [HasFiniteBiproducts D]

instance fullLift [F.Full] : (Mat_.lift F).Full where
  map_surjective f := by
    refine ⟨fun i j => F.preimage (biproduct.components f i j), ?_⟩
    apply biproduct.matrixEquiv.injective
    funext i j
    exact (biproduct.matrix_components _ i j).trans (F.map_preimage _)

variable [IsIdempotentComplete D]

/-- Extend an additive functor to formal sums and their idempotent summands. -/
def complete : Karoubi (Mat_ C) ⥤ D :=
  (functorExtension _ _).obj (Mat_.lift F)

instance : (complete F).Additive := by
  let : (toKaroubiEquivalence D).inverse.Additive :=
    (toKaroubiEquivalence D).inverse_additive
  change (((functorExtension₂ _ _).obj (Mat_.lift F)) ⋙ (toKaroubiEquivalence D).inverse).Additive
  infer_instance

instance [F.Full] : (complete F).Full := by
  change (((functorExtension₂ _ _).obj (Mat_.lift F)) ⋙ (toKaroubiEquivalence D).inverse).Full
  infer_instance

theorem faithful_of_complete [h : (complete F).Faithful] : F.Faithful := by
  have : (Mat_.lift F).Faithful := by
    constructor
    intro X Y f g e
    apply (toKaroubi _).map_injective
    apply (complete F).map_injective
    apply (toKaroubiEquivalence D).inverse.congr_map
    exact Karoubi.hom_ext _ _ e
  exact Functor.Faithful.of_iso (Mat_.embeddingLiftIso F)

end CatLib.AdditiveEnvelope

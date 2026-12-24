/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 16:49:17 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Braid.Transformations

/-! # The universal property of the braid category

Joyal–Street, *Braided tensor categories*. Evaluation at the generating
strand induces an equivalence from the category of strong braided
monoidal functors and monoidal natural transformations to the target.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable (C D : Type*) [Category* C] [Category* D]
  [MonoidalCategory C] [MonoidalCategory D] [BraidedCategory C] [BraidedCategory D]

/-- Strong braided functors with the usual monoidal natural transformations. -/
structure BraidedFunctor where
  toFunctor : C ⥤ D
  braided : toFunctor.Braided := by infer_instance

attribute [instance] BraidedFunctor.braided

namespace BraidedFunctor
variable {C D}

/-- Forget to Mathlib's category of lax monoidal functors. -/
def forget (F : BraidedFunctor C D) : LaxMonoidalFunctor C D :=
  .of F.toFunctor

instance : Category (BraidedFunctor C D) :=
  inferInstanceAs (Category (InducedCategory _ forget))

def hom {F G : BraidedFunctor C D} (f : F ⟶ G) : F.toFunctor ⟶ G.toFunctor := f.hom.hom

instance {F G : BraidedFunctor C D} (f : F ⟶ G) : NatTrans.IsMonoidal (hom f) :=
  f.hom.isMonoidal

def homMk {F G : BraidedFunctor C D} (t : F.toFunctor ⟶ G.toFunctor) [NatTrans.IsMonoidal t] :
    F ⟶ G := ⟨⟨t, inferInstanceAs (NatTrans.IsMonoidal t)⟩⟩

@[ext] theorem hom_ext {F G : BraidedFunctor C D} {f g : F ⟶ G} (h : hom f = hom g) : f = g :=
  InducedCategory.hom_ext (LaxMonoidalFunctor.hom_ext h)

end BraidedFunctor

namespace Braid

/-- Evaluate braided functors at the single strand. -/
def atStrand : BraidedFunctor Braid C ⥤ C where
  obj F := F.toFunctor.obj strand
  map f := (BraidedFunctor.hom f).app strand

/-- Every arrow lifts, and its lift is forced on every tensor power. -/
def fullyFaithful : (atStrand C).FullyFaithful where
  preimage {F G} f := BraidedFunctor.homMk (extend (F := F.toFunctor) (G := G.toFunctor) f)
  map_preimage {F G} f := components_strand (F := F.toFunctor) (G := G.toFunctor) f
  preimage_map {F G} f := by
    apply BraidedFunctor.hom_ext
    apply transformation_ext
    exact components_strand (F := F.toFunctor) (G := G.toFunctor) ((BraidedFunctor.hom f).app strand)

/-- The inverse functor is explicit. It uses the Artin group action and
the natural transformation extending a given map of objects. -/
def powers : C ⥤ BraidedFunctor Braid C where
  obj X := ⟨evaluate X, inferInstance⟩
  map {X Y} f := (fullyFaithful C).preimage (X := ⟨evaluate X, inferInstance⟩)
    (Y := ⟨evaluate Y, inferInstance⟩) ((evaluateStrand X).hom ≫ f ≫ (evaluateStrand Y).inv)
  map_id X := by
    apply (fullyFaithful C).map_injective
    rw [Functor.FullyFaithful.map_preimage, (atStrand C).map_id, Category.id_comp, Iso.hom_inv_id]
  map_comp f g := by
    apply (fullyFaithful C).map_injective
    rw [(atStrand C).map_comp, Functor.FullyFaithful.map_preimage,
      Functor.FullyFaithful.map_preimage, Functor.FullyFaithful.map_preimage]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]

theorem powers_map {X Y : C} (f : X ⟶ Y) :
    (atStrand C).map ((powers C).map f) =
      (evaluateStrand X).hom ≫ f ≫ (evaluateStrand Y).inv :=
  (fullyFaithful C).map_preimage _

def counit : powers C ⋙ atStrand C ≅ 𝟭 C :=
  NatIso.ofComponents (fun X => evaluateStrand X) (by
    intro X Y f
    change (atStrand C).map ((powers C).map f) ≫ _ = _ ≫ f
    rw [powers_map, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id])

def unit : 𝟭 (BraidedFunctor Braid C) ≅ atStrand C ⋙ powers C :=
  NatIso.ofComponents (fun F =>
    (fullyFaithful C).preimageIso (X := F) (Y := (powers C).obj ((atStrand C).obj F))
      (evaluateStrand ((atStrand C).obj F)).symm) (by
    intro F G f
    apply (fullyFaithful C).map_injective
    simp only [Functor.id_map, Functor.comp_map, (atStrand C).map_comp,
      Functor.FullyFaithful.preimageIso_hom, Functor.FullyFaithful.map_preimage, Iso.symm_hom,
      powers_map, Iso.inv_hom_id_assoc])

/-- The free braided monoidal category on one object. -/
def universal : BraidedFunctor Braid C ≌ C :=
  CategoryTheory.Equivalence.mk (atStrand C) (powers C) (unit C) (counit C)

theorem universal_obj (F : BraidedFunctor Braid C) :
    (universal C).functor.obj F = F.toFunctor.obj strand := rfl

theorem universal_inverse (X : C) :
    ((universal C).inverse.obj X).toFunctor = evaluate X := rfl

end Braid
end CatLib

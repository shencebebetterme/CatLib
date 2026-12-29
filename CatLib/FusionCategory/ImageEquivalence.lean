/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:25:00 +08:00
-/
module

public import CatLib.FusionCategory.EssentialImage
public import CatLib.CategoryTheory.Monoidal.LaxTensorLift
import CatLib.CategoryTheory.Semisimple.EssentialImage

/-! # Identifying a fusion factor by its simple objects

A fully faithful linear tensor functor with the prescribed images of simples
identifies its source with the fusion subcategory they support. The
corestriction retains the functor's monoidal and braided structure.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionImage
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory

variable (k : Type*) [Field k] [IsAlgClosed k] {A C : Type*} [Category* A] [Category* C]
    [FusionCategory k A] [FusionCategory k C]
    (F : A ⥤ C) [F.Additive] [F.Linear k] (ff : F.FullyFaithful)
    (S : ClosedSimpleClasses k C) (h : ∀ X, S.property X ↔ F.essImage X)

include ff in
/-- Matching the simple representatives suffices to determine the full image. -/
theorem property_of_labels [F.Monoidal] {I : Type*}
    (e : I ≃ SimpleClass A) (f : I ≃ SimpleClass S.Category)
    (p : ∀ i, Nonempty (F.obj (e i).rep ≅ (S.simpleEquiv (f i)).val.rep))
    (X : C) : S.property X ↔ F.essImage X := by
  let := ff.faithful
  have eq : S = classes k F ff := by
    apply le_antisymm
    · intro j hj
      obtain ⟨i,hi⟩ := (f.trans S.simpleEquiv).surjective ⟨j,hj⟩
      have a : (S.simpleEquiv (f i)).val = j := congrArg Subtype.val hi
      exact ⟨(e i).rep,⟨(p i).some ≪≫ eqToIso (congrArg SimpleClass.rep a)⟩⟩
    · rintro j ⟨Y,⟨q⟩⟩
      let := Simple.of_iso q
      let := simple_of_faithful_obj F Y
      obtain ⟨i,hi⟩ := e.surjective (SimpleClass.of Y)
      have u : (e i).rep ≅ Y :=
        eqToIso (congrArg SimpleClass.rep hi) ≪≫ SimpleClass.repOfIso Y
      have a : (S.simpleEquiv (f i)).val = j :=
        SimpleClass.eq_of_iso ((p i).some.symm ≪≫ F.mapIso u ≪≫ q)
      exact a ▸ (S.simpleEquiv (f i)).property
  rw [eq,property]

/-- The given functor with its codomain restricted to the full image. -/
def through : A ⥤ S.Category :=
  S.property.lift F (fun X => (h _).mpr (F.obj_mem_essImage X))

instance throughAdditive : (through k F S h).Additive :=
  ⟨fun {_ _ _ _} => S.property.hom_ext F.map_add⟩

instance throughLinear : (through k F S h).Linear k :=
  ⟨fun f c => S.property.hom_ext (F.map_smul c f)⟩

def throughFullyFaithful : (through k F S h).FullyFaithful where
  preimage f := ff.preimage f.hom
  map_preimage f := S.property.hom_ext (ff.map_preimage f.hom)
  preimage_map f := ff.preimage_map f

instance throughEssSurj : (through k F S h).EssSurj := ⟨fun Y => by
  obtain ⟨X,⟨e⟩⟩ := (h _).mp Y.property
  exact ⟨X,⟨S.property.isoMk e⟩⟩⟩

include ff in
omit [IsAlgClosed k] [FusionCategory k A] [F.Additive] [Functor.Linear k F] in
theorem throughEquivalence : (through k F S h).IsEquivalence := by
  let g := throughFullyFaithful k F ff S h
  let := g.full
  let := g.faithful
  exact {}

variable [Fintype (SimpleClass C)]

instance throughMonoidal [F.Monoidal] : (through k F S h).Monoidal :=
  monoidalLift S.property F _

instance throughBraided [BraidedCategory A] [BraidedCategory C] [F.Braided] :
    (through k F S h).Braided where
  braided X Y := S.property.hom_ext (Functor.LaxBraided.braided (F := F) X Y)

end CatLib.FusionImage

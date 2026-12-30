/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 04:11:58 +08:00
-/
module

public import CatLib.FusionCategory.Unitarity.EquivalenceGroupoid.Composition

/-! # Reutter, Corollaries 3 and 7. Forgetting unitary structures -/
@[expose] public section
noncomputable section
namespace CatLib.Unitary.EquivalenceGroupoid
open CategoryTheory
universe v u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {b d : Bool} {k : Arrows}


variable {X Y : Obj.{v,u} b true k}

def Arrow.forget (F : Arrow X Y) : Arrow X.forget Y.forget where
  obj := F.obj
  equiv := F.equiv
  braided := F.braided
  unitary h := Bool.noConfusion h

def forget (b : Bool) (k : Arrows := .equivalences) : StrictPseudofunctor (Obj.{v,u} b true k) (Obj.{v,u} b false k) := by
  exact StrictPseudofunctor.mk' {
    obj := Obj.forget
    map := fun g => Arrow.forget g
    map₂ := fun η => ⟨η.iso,η.mon⟩
    map₂_id := fun _ => rfl
    map₂_comp := fun _ _ => rfl
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl
    map₂_whisker_left := by
      intros
      erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
      rfl
    map₂_whisker_right := by
      intros
      erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
      rfl
    map₂_left_unitor := by
      intros
      erw [eqToHom_refl, Category.id_comp]
      rfl
    map₂_right_unitor := by
      intros
      erw [eqToHom_refl, Category.id_comp]
      rfl
    map₂_associator := by
      intros
      erw [eqToHom_refl, Category.id_comp, Category.comp_id]
      rfl }


/-- Every underlying linear tensor functor admits a unitary replacement between
the chosen lifts. This holds for any choices of the unitary structures. -/
theorem replace (F : Arrow X.forget Y.forget) :
    ∃ G : Arrow X Y, Nonempty (G.forget ≅ F) := by
  let : UnitaryFusionCategory X.forget.carrier := X.unitary rfl
  let : UnitaryFusionCategory Y.forget.carrier := Y.unitary rfl
  obtain ⟨G,m,i,a,l,c,h⟩ := replace_tensor F.obj
  let H : Arrow X Y := {
    obj := G
    equiv t := by
      let := F.equiv t
      exact Functor.isEquivalence_of_iso i
    braided p := by
      let : BraidedCategory X.forget.carrier := X.braid p
      let : BraidedCategory Y.forget.carrier := Y.braid p
      let := F.asBraided p
      let := Functor.LaxBraided.ofNatIso i
      exact Functor.LaxBraided.braided (F := G)
    unitary _ := h }
  exact ⟨H,⟨(cellIso (F := F) (G := H.forget) i).symm⟩⟩

theorem local_equivalence (X Y : Obj.{v,u} b true k) :
    ((forget b k).toPseudofunctor.mapFunctor X Y).IsEquivalence where
  faithful := ⟨fun {_ _ _ _} h => Cell.ext (congrArg (fun x => x.iso.hom) h)⟩
  full := ⟨fun a => ⟨⟨a.iso,a.mon⟩,rfl⟩⟩
  essSurj := ⟨fun F => replace F⟩

/-- Forgetting the dagger is a biequivalence for all tensor functors,
with or without a braiding. Restriction to equivalences recovers
Reutter, Corollaries 3 and 7. -/
theorem biequivalence (b : Bool) (k : Arrows := .equivalences) : TwoCategory.IsBiequivalence (forget.{v,u} b k).toPseudofunctor where
  onHom := local_equivalence
  onObjects Y := by
    obtain ⟨X,rfl⟩ := Obj.surjective b k Y
    exact ⟨X,⟨Bicategory.Equivalence.id _⟩⟩

end CatLib.Unitary.EquivalenceGroupoid

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 04:05:38 +08:00
-/
module

public import CatLib.FusionCategory.Unitarity.Equivalences
public import CatLib.FusionCategory.Unitarity.Braiding.Inverse
public import CatLib.TwoCategory.Biequivalence

/-! # The two groupoids of fusion categories, with or without a braiding -/
@[expose] public section
noncomputable section
namespace CatLib.Unitary.EquivalenceGroupoid
open CategoryTheory
universe v u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {b d : Bool}

structure StarStructure (C : Type u) [Category.{v} C] [FusionCategory ℂ C] where
  [star : CStarCategory C]
  [comp : UnitaryMonoidalCategory C]

/-- The first flag asks for a braiding, the second asks for a specified
unitary structure in addition to mere unitarizability. -/
structure Obj (b d : Bool) where
  carrier : Type u
  [category : Category.{v} carrier]
  [fusion : FusionCategory ℂ carrier]
  braid : b = true → BraidedCategory carrier
  possible : Nonempty (StarStructure carrier)
  choice : d = true → StarStructure carrier

attribute [instance] Obj.category Obj.fusion

@[instance_reducible] def Obj.unitary (X : Obj.{v,u} b d) (t : d = true) : UnitaryFusionCategory X.carrier := by
  let := (X.choice t).star
  let := (X.choice t).comp
  exact UnitaryFusionCategory.ofExisting X.carrier

theorem Obj.unitary_braid (X : Obj.{v,u} true true) :
    letI := X.unitary rfl
    letI := X.braid rfl
    ∀ A B : X.carrier, IsUnitaryIso (β_ A B) := by
  let := X.unitary rfl
  let := X.braid rfl
  exact automatic_braiding

def Obj.forget (X : Obj.{v,u} b true) : Obj.{v,u} b false where
  carrier := X.carrier
  braid := X.braid
  possible := X.possible
  choice h := Bool.noConfusion h

theorem Obj.surjective (b : Bool) : Function.Surjective (Obj.forget.{v,u} (b := b)) := by
  intro A
  obtain @⟨C,c,f,β,p,t⟩ := A
  exact ⟨@Obj.mk b true C c f β p (fun _ => p.some),by
    unfold Obj.forget
    congr
    funext h
    contradiction⟩

structure Arrow (X Y : Obj.{v,u} b d) where
  obj : X.carrier ⥤ Y.carrier
  [add : obj.Additive]
  [linear : obj.Linear ℂ]
  [equiv : obj.IsEquivalence]
  [mon : obj.Monoidal]
  braided (p : b = true) : letI := X.braid p; letI := Y.braid p;
    ∀ A B, Functor.LaxMonoidal.μ obj A B ≫ obj.map (β_ A B).hom =
      (β_ (obj.obj A) (obj.obj B)).hom ≫ Functor.LaxMonoidal.μ obj B A
  unitary (p : d = true) : letI := X.unitary p; letI := Y.unitary p; IsUnitary obj

attribute [instance] Arrow.add Arrow.linear Arrow.equiv Arrow.mon
variable {X Y Z W : Obj.{v,u} b d}

@[instance_reducible] def Arrow.asBraided (F : Arrow X Y) (p : b = true) :
    letI := X.braid p
    letI := Y.braid p
    F.obj.Braided := by
  let := X.braid p
  let := Y.braid p
  exact { F.mon with braided := F.braided p }

def Arrow.id (X : Obj.{v,u} b d) : Arrow X X where
  obj := 𝟭 X.carrier
  braided p := by let := X.braid p; exact Functor.LaxBraided.braided (F := 𝟭 X.carrier)
  unitary p := by
    let := X.unitary p
    exact ⟨fun _ => rfl,DaggerCategory.dagger_id _,fun _ _ => DaggerCategory.dagger_id _⟩

def Arrow.comp (F : Arrow X Y) (G : Arrow Y Z) : Arrow X Z where
  obj := F.obj ⋙ G.obj
  braided p := by
    let := X.braid p
    let := Y.braid p
    let := Z.braid p
    let := F.asBraided p
    let := G.asBraided p
    exact Functor.LaxBraided.braided (F := F.obj ⋙ G.obj)
  unitary p := by
    let := X.unitary p
    let := Y.unitary p
    let := Z.unitary p
    have f := F.unitary p
    have g := G.unitary p
    refine ⟨fun u => by simp only [Functor.comp_map,f.map,g.map],?_,?_⟩
    · rw [Functor.LaxMonoidal.comp_ε,Functor.OplaxMonoidal.comp_η,
        DaggerCategory.dagger_comp,g.unit,← g.map,f.unit]
    · intro A B
      rw [Functor.LaxMonoidal.comp_μ,Functor.OplaxMonoidal.comp_δ,
        DaggerCategory.dagger_comp,g.tensor,← g.map,f.tensor]

end CatLib.Unitary.EquivalenceGroupoid

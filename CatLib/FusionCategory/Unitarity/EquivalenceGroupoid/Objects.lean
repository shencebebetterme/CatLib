/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 04:05:38 +08:00
-/
module

public import CatLib.FusionCategory.Unitarity.Equivalences
public import CatLib.FusionCategory.Unitarity.Braiding.Inverse
public import CatLib.TwoCategory.Biequivalence

/-! # Linear tensor functors between unitarizable fusion categories -/
@[expose] public section
noncomputable section
namespace CatLib.Unitary.EquivalenceGroupoid
open CategoryTheory
universe v u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- Select all linear tensor functors or the sub-bicategory of equivalences. -/
inductive Arrows
  | all
  | equivalences

variable {b d : Bool} {k : Arrows}

structure StarStructure (C : Type u) [Category.{v} C] [FusionCategory ℂ C] where
  [star : CStarCategory C]
  [comp : UnitaryMonoidalCategory C]

/-- The first flag asks for a braiding, the second asks for a specified
unitary structure in addition to mere unitarizability. -/
structure Obj (b d : Bool) (k : Arrows := .equivalences) where
  carrier : Type u
  [category : Category.{v} carrier]
  [fusion : FusionCategory ℂ carrier]
  braid : b = true → BraidedCategory carrier
  possible : Nonempty (StarStructure carrier)
  choice : d = true → StarStructure carrier

attribute [instance] Obj.category Obj.fusion

@[instance_reducible] def Obj.unitary (X : Obj.{v,u} b d k) (t : d = true) : UnitaryFusionCategory X.carrier := by
  let := (X.choice t).star
  let := (X.choice t).comp
  exact UnitaryFusionCategory.ofExisting X.carrier

theorem Obj.unitary_braid (X : Obj.{v,u} true true k) :
    letI := X.unitary rfl
    letI := X.braid rfl
    ∀ A B : X.carrier, IsUnitaryIso (β_ A B) := by
  let := X.unitary rfl
  let := X.braid rfl
  exact automatic_braiding

def Obj.forget (X : Obj.{v,u} b true k) : Obj.{v,u} b false k where
  carrier := X.carrier
  braid := X.braid
  possible := X.possible
  choice h := Bool.noConfusion h

theorem Obj.surjective (b : Bool) (k : Arrows := .equivalences) : Function.Surjective (Obj.forget.{v,u} (b := b) (k := k)) := by
  intro A
  obtain @⟨C,c,f,β,p,t⟩ := A
  exact ⟨@Obj.mk b true k C c f β p (fun _ => p.some),by
    unfold Obj.forget
    congr
    funext h
    contradiction⟩

structure Arrow (X Y : Obj.{v,u} b d k) where
  obj : X.carrier ⥤ Y.carrier
  [add : obj.Additive]
  [linear : obj.Linear ℂ]
  equiv : k = .equivalences → obj.IsEquivalence
  [mon : obj.Monoidal]
  braided (p : b = true) : letI := X.braid p; letI := Y.braid p;
    ∀ A B, Functor.LaxMonoidal.μ obj A B ≫ obj.map (β_ A B).hom =
      (β_ (obj.obj A) (obj.obj B)).hom ≫ Functor.LaxMonoidal.μ obj B A
  unitary (p : d = true) : letI := X.unitary p; letI := Y.unitary p; IsUnitary obj

attribute [instance] Arrow.add Arrow.linear Arrow.mon

instance Arrow.isEquivalence {X Y : Obj.{v,u} b d .equivalences} (F : Arrow X Y) :
    F.obj.IsEquivalence := F.equiv rfl

variable {X Y Z W : Obj.{v,u} b d k}

@[instance_reducible] def Arrow.asBraided (F : Arrow X Y) (p : b = true) :
    letI := X.braid p
    letI := Y.braid p
    F.obj.Braided := by
  let := X.braid p
  let := Y.braid p
  exact { F.mon with braided := F.braided p }

def Arrow.id (X : Obj.{v,u} b d k) : Arrow X X where
  obj := 𝟭 X.carrier
  equiv _ := inferInstance
  braided p := by let := X.braid p; exact Functor.LaxBraided.braided (F := 𝟭 X.carrier)
  unitary p := by
    let := X.unitary p
    exact ⟨fun _ => rfl,DaggerCategory.dagger_id _,fun _ _ => DaggerCategory.dagger_id _⟩

def Arrow.comp (F : Arrow X Y) (G : Arrow Y Z) : Arrow X Z where
  obj := F.obj ⋙ G.obj
  equiv h := by
    let := F.equiv h
    let := G.equiv h
    infer_instance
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
    exact (F.unitary p).comp (G.unitary p)

end CatLib.Unitary.EquivalenceGroupoid

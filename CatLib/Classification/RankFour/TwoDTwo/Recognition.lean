/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:12:02 +08:00
-/
module

public import CatLib.Classification.RankFour.TwoDTwo.Products
public import CatLib.Classification.RankFour.TwoDTwo.Numbering
public import CatLib.FusionCategory.FusionChannels.FamilyRecognition
public import CatLib.FusionCategory.Grothendieck.MarkedClasses

/-! # Recognition of the 2D2 tensor product from a common transition system -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.TwoDTwo
open CategoryTheory MonoidalCategory FusionTable FusionCenter
open TensorCategory ChannelComparison FourWords
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
attribute [local instance] Abelian.hasFiniteBiproducts

universe u v

local notation "L" => Model.evenPart2D2.table_laws

def enumeration : State ≃ Fin 4 :=
  Equiv.ofBijective idx ⟨idx_injective,by
    intro i
    fin_cases i
    · exact ⟨base,rfl⟩
    · exact ⟨lineState,rfl⟩
    · exact ⟨mixed,rfl⟩
    · exact ⟨generator,rfl⟩⟩

def normal (P : Realization ℂ L) :
    Labels (normalWords (P.labels 1).rep (P.labels 3).rep) where
  index := P.labels
  iso
    | 0 => normalIso P.table_eq base
    | 1 => normalIso P.table_eq lineState
    | 2 => normalIso P.table_eq mixed
    | 3 => normalIso P.table_eq generator

def inputs (P : Realization ℂ L) :
    Labels (fun i => (word (tensorRight (P.labels 1).rep)
      (tensorRight (P.labels 3).rep) i).obj (𝟙_ P.C)) where
  index := enumeration.trans P.labels
  iso i := (presentation _ _ i).app (𝟙_ P.C) ≪≫ λ_ _ ≪≫ normalIso P.table_eq i

variable {P : Realization.{u,0} ℂ L} {Q : Realization.{v,0} ℂ L}
    {M : Matrices} {X : Splitting (P.labels 1).rep (P.labels 3).rep}
    {Y : Splitting (Q.labels 1).rep (Q.labels 3).rep}

/-- The equivalence carries each of the four numbered simple objects to
its counterpart, even in the two isotypic blocks of multiplicity two. -/
theorem based_equivalence (x : X.diagram.Realizes M) (y : Y.diagram.Realizes M) :
    P.identification.BasedEquivalent Q.identification := by
  obtain ⟨E,l,⟨w⟩⟩ := (inputs P).equivalence (k := ℂ) (inputs Q)
  let a : E.functor.Additive := Functor.additive_of_preserves_binary_products _
  obtain ⟨p,q,H⟩ := X.diagram.intertwiners Y.diagram
    ((inputs P).generators ℂ) (X := 𝟙_ P.C) (Z := 𝟙_ Q.C) (F := E.functor) rfl w x y
  let d := (normal P).generators ℂ
  obtain ⟨r⟩ := TensorLink.monoidal_of_generators (F := E.functor)
    (show 𝟙_ Q.C ≅ E.functor.obj (𝟙_ P.C) from w base) d rfl _ (Splitting.products H d rfl)
  refine ⟨E,l,⟨r⟩,fun i => ?_⟩
  obtain ⟨j,rfl⟩ := enumeration.surjective i
  exact ⟨E.functor.mapIso ((inputs P).iso j).symm ≪≫ (w j).symm ≪≫ (inputs Q).iso j⟩

theorem equivalence (x : X.diagram.Realizes M) (y : Y.diagram.Realizes M) :
    IsTensorEquivalent ℂ P.C Q.C := by
  obtain ⟨E,l,⟨r⟩,_⟩ := based_equivalence (P := P) (Q := Q) x y
  exact (isTensorEquivalent_iff ℂ P.C Q.C).mpr
    ⟨E,r,Functor.additive_of_preserves_binary_products E.functor,l⟩

end CatLib.RankFour.TwoDTwo

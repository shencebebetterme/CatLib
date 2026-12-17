/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 07:53:09 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.HopfModule
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers

/-! # Coinvariants and free Hopf module morphisms -/

@[expose] public section
namespace CatLib.Bimonad
open CategoryTheory MonoidalCategory Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
open MonadAlgebras
variable {T : Monad C} [IsBimonad T]
open Limits
namespace RightModule
variable (M : RightModule T)

/-- A chosen equalizer of the coaction and the trivial coaction. -/
structure Coinvariants where
  X : C
  i : X ⟶ M.obj.A
  eq : i ≫ M.ρ.f = i ≫ trivial T M.obj.A
  limit : IsLimit (Fork.ofι i eq : Fork M.ρ.f (trivial T M.obj.A))

def Coinvariants.Preserved (c : M.Coinvariants) :=
  Nonempty (IsLimit (Fork.ofι (T.map c.i) (by rw [← T.map_comp,← T.map_comp,c.eq]) :
    Fork (T.map M.ρ.f) (T.map (trivial T M.obj.A))))

def HasPreserved (T : Monad C) [IsBimonad T] :=
  ∀ N : RightModule T, ∃ c : N.Coinvariants, c.Preserved

theorem hasPreserved (T : Monad C) [IsBimonad T] [HasEqualizers C]
    [PreservesLimitsOfShape WalkingParallelPair T.toFunctor] : HasPreserved T := by
  intro N
  let c : N.Coinvariants :=
    ⟨_,equalizer.ι _ _,equalizer.condition _ _,equalizerIsEqualizer _ _⟩
  exact ⟨c,⟨isLimitOfHasEqualizerOfPreservesLimit T.toFunctor _ _⟩⟩

variable {M} {X : C}

theorem colinear_iff (f : T.free.obj X ⟶ M.obj) :
    f ≫ M.ρ = coaction T X ≫ f ▷ T.free.obj (𝟙_ C) ↔
    (T.η.app X ≫ f.f) ≫ M.ρ.f = (T.η.app X ≫ f.f) ≫ trivial T M.obj.A := by
  rw [← (freeEquiv X _).injective.eq_iff]
  change T.η.app X ≫ f.f ≫ M.ρ.f =
    T.η.app X ≫ (coaction T X).f ≫ f.f ▷ T.obj (𝟙_ C) ↔ _
  rw [← Category.assoc (T.η.app X) (coaction T X).f,coaction_unit,Category.assoc,
    ← comp_whiskerRight]
  erw [← trivial_natural T (T.η.app X ≫ f.f),Category.assoc,Category.assoc]

theorem generator (f : (free T).obj X ⟶ M) :
    (T.η.app X ≫ f.map.f) ≫ M.ρ.f = (T.η.app X ≫ f.map.f) ≫ trivial T M.obj.A :=
  (colinear_iff f.map).mp f.colinear

def induce (i : X ⟶ M.obj.A) (eq : i ≫ M.ρ.f = i ≫ trivial T M.obj.A) :
    (free T).obj X ⟶ M where
  map := (freeEquiv X M.obj).symm i
  colinear := by
    apply (colinear_iff (M := M) _).mpr
    change freeEquiv X M.obj ((freeEquiv X M.obj).symm i) ≫ _ =
      freeEquiv X M.obj ((freeEquiv X M.obj).symm i) ≫ _
    rw [Equiv.apply_symm_apply,eq]

theorem induce_f (i : X ⟶ M.obj.A) (eq : i ≫ M.ρ.f = i ≫ trivial T M.obj.A) :
    (induce i eq).map.f = T.map i ≫ M.obj.a := rfl

end RightModule
end CatLib.Bimonad

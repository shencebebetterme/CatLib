/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 09:31:53 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.FactorTrees
public import CatLib.FusionCategory.Grading.CentralFactors

/-! # The two central factorizations of a product of three lines -/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory MonoidalCategory Limits
open scoped Classical
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] {C : Type (u+1)} [Category.{u} C] [FusionCategory k C]
    [Fintype (SimpleClass C)] {G : Type u} [Group G] (γ : FusionGrading k C G)
attribute [local instance] Abelian.hasFiniteBiproducts
attribute [local instance] neutralFusionCategory
set_option maxHeartbeats 1200000
local notation "D" => γ.Component 1
variable {γ}
namespace Frame
variable (P : γ.Frame)
local notation "J" => γ.homogeneousInclusion
local notation "I" => ObjectProperty.ι (γ.component k C 1)

variable (r : P.Central)

open FactorTrees
local notation "R" => RelativeCenter (I)
local notation "U" => RelativeCenter.forget (I)
variable {g h l m n a : G}
set_option backward.isDefEq.respectTransparency false

def pairAt (p : g*h = m) : (P.factor g h).obj ⊗ P.X m ≅ P.X g ⊗ P.X h :=
  whiskerLeftIso _ (eqToIso (congrArg P.X p.symm)) ≪≫ P.factorIso g h

def relativePair (p : g*h = m) :
    P.relativeFactor r g h ⊗ P.relativeLine r m ≅ P.relativeLine r g ⊗ P.relativeLine r h :=
  whiskerLeftIso _ (eqToIso (congrArg (P.relativeLine r) p.symm)) ≪≫ P.relativeFactorIso r g h

theorem forget_pair (p : g*h = m) : (U).mapIso (P.relativePair r p) = P.pairAt p := by
  subst m
  apply Iso.ext
  have e := congrArg Iso.hom (P.forget_relativeFactorIso r g h)
  exact congrArg ((P.factor g h).obj ◁ 𝟙 (P.X (g*h)) ≫ ·) e

def leftTree (p : g*h = m) (e : m*l = a) :
    ((P.factor g h).obj ⊗ (P.factor m l).obj) ⊗ P.X a ≅ (P.X g ⊗ P.X h) ⊗ P.X l :=
  left (P.pairAt p) (P.pairAt e)

def rightTree (q : h*l = n) (f : g*n = a) :
    ((P.factor h l).obj ⊗ (P.factor g n).obj) ⊗ P.X a ≅ P.X g ⊗ P.X h ⊗ P.X l :=
  right (P.pairAt q) (P.pairAt f) ((r g).β (P.factor h l)).symm

def relativeLeft (p : g*h = m) (e : m*l = a) :
    (P.relativeFactor r g h ⊗ P.relativeFactor r m l) ⊗ P.relativeLine r a ≅
      (P.relativeLine r g ⊗ P.relativeLine r h) ⊗ P.relativeLine r l :=
  left (P.relativePair r p) (P.relativePair r e)

def relativeRight (q : h*l = n) (f : g*n = a) :
    (P.relativeFactor r h l ⊗ P.relativeFactor r g n) ⊗ P.relativeLine r a ≅
      P.relativeLine r g ⊗ P.relativeLine r h ⊗ P.relativeLine r l :=
  right (P.relativePair r q) (P.relativePair r f)
    (RelativeCenter.crossingSupported (P.relativeLine r g) (P.relativeFactor r h l)
      (P.factor h l).property).symm

theorem forget_left (p : g*h = m) (e : m*l = a) :
    (U).mapIso (P.relativeLeft r p e) = P.leftTree p e := by
  apply Iso.ext
  unfold leftTree
  rw [← P.forget_pair r p,← P.forget_pair r e]
  rfl

theorem forget_right (q : h*l = n) (f : g*n = a) :
    (U).mapIso (P.relativeRight r q f) = P.rightTree r q f := by
  apply Iso.ext
  unfold rightTree
  rw [← P.forget_pair r q,← P.forget_pair r f]
  rfl

end Frame

end CatLib.FusionGrading

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 09:56:14 +08:00
-/
module

public import CatLib.FusionCategory.Grading.OuterTransport

/-! # A common comparison for a final neutral object or a final line -/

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

open Category FactorTrees
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

/-- Data for the last input T of the pentagon. The outgoing degree of X_g ⊗ T
is g when T is neutral and g*l when T is the chosen line of degree l. -/
structure Tail where
  obj : C
  out : G → G
  mul (g h : G) : out (g*h) = g * out h
  coeff : G → γ.Component 1
  eval (g : G) : (coeff g).obj ⊗ P.X (out g) ≅ P.X g ⊗ obj
  compare (g h : G) : (P.twist g).obj (coeff h) ⊗ P.factor g (out h) ≅ P.factor g h ⊗ coeff (g*h)
  spec (g h : G) :
    (liftRight (eval h) (P.factorIso g (out h)) (P.move g (coeff h))).hom ≫
        (α_ (P.X g) (P.X h) obj).inv =
      (compare g h).hom.hom ▷ P.X (g * out h) ≫
        (left (P.factorIso g h)
          (whiskerLeftIso _ (eqToIso (congrArg P.X (mul g h).symm)) ≪≫ eval (g*h))).hom

def lineTail (l : G) : P.Tail where
  obj := P.X l
  out g := g*l
  mul g h := mul_assoc g h l
  coeff g := P.factor g l
  eval g := P.factorIso g l
  compare g h := P.omega g h l
  spec g h := P.omega_spec g h l

def neutralTail (V : D) : P.Tail where
  obj := V.obj
  out g := g
  mul _ _ := rfl
  coeff g := (P.twist g).obj V
  eval g := P.move g V
  compare g h := P.chi g h V
  spec g h := by
    have w := P.chi_spec g h V
    simp only [nest,across,liftRight,left,FactorTrees.append,Iso.trans_hom,
      Iso.symm_hom,whiskerLeftIso_hom,whiskerRightIso_hom,assoc,eqToIso_refl,Iso.refl_hom,
      whiskerLeft_id,id_comp] at w ⊢
    exact w

theorem pair_self (g h : G) : P.pairAt (rfl : g*h = g*h) = P.factorIso g h := by
  apply Iso.ext
  simp [pairAt]

namespace Tail
variable {P} (t : P.Tail) {g h m n a : G}

def evalAt (p : t.out g = m) : (t.coeff g).obj ⊗ P.X m ≅ P.X g ⊗ t.obj :=
  whiskerLeftIso _ (eqToIso (congrArg P.X p.symm)) ≪≫ t.eval g

theorem eval_self (g : G) : t.evalAt (rfl : t.out g = t.out g) = t.eval g := by
  apply Iso.ext
  simp [evalAt]

def compareAt (p : g*h = m) (q : t.out h = n) :
    (P.twist g).obj (t.coeff h) ⊗ P.factor g n ≅ P.factor g h ⊗ t.coeff m := by
  subst m n
  exact t.compare g h

theorem compare_spec (p : g*h = m) (q : t.out h = n) (e : t.out m = a) (f : g*n = a) :
    (liftRight (t.evalAt q) (P.pairAt f) (P.move g (t.coeff h))).hom ≫
        (α_ (P.X g) (P.X h) t.obj).inv =
      (t.compareAt p q).hom.hom ▷ P.X a ≫
        (left (P.pairAt p) (t.evalAt e)).hom := by
  subst m n f
  rw [eval_self,pair_self,pair_self]
  exact t.spec g h

end Tail
end Frame

end CatLib.FusionGrading

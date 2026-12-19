/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 09:57:08 +08:00
-/
module

public import CatLib.FusionCategory.Grading.OuterComparison

/-! # Outer-action modification and four-line pentagon -/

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

variable {g h l m n o a i j : G}

def omegaAt (l : G) (p : g*h = m) (q : h*l = n) :
    (P.twist g).obj (P.factor h l) ⊗ P.factor g n ≅ P.factor g h ⊗ P.factor m l :=
  (P.lineTail l).compareAt p q

def chiAt (p : g*h = m) (V : D) :
    (P.twist g).obj ((P.twist h).obj V) ⊗ P.factor g h ≅ P.factor g h ⊗ (P.twist m).obj V := by
  subst m
  exact P.chi g h V

theorem chiAt_spec (p : g*h = m) (V : D) :
    (nest (across (P.move g ((P.twist h).obj V)) (P.move h V)) (P.pairAt p)).hom =
      (P.chiAt p V).hom.hom ▷ P.X m ≫
        (left (P.pairAt p) (P.move m V)).hom := by
  subst m
  rw [pair_self]
  exact P.chi_spec g h V

namespace Tail
variable {P} (t : P.Tail)

/-- The long and short paths in the neutral category. Degrees at the
internal vertices can be named independently of parenthesization. -/
theorem pentagon (p : g*h = m) (q : h*l = n) (u : t.out l = o)
    (d : m*l = j) (e : g*n = j) (v : t.out n = i) (w : h*o = i) :
    (P.twist g).map (t.compareAt q u).hom ▷ P.factor g i ≫
      ((P.psi g (P.factor h l) (t.coeff n)).hom ▷ P.factor g i ≫
        (α_ _ _ _).hom ≫ (P.twist g).obj (P.factor h l) ◁ (t.compareAt e v).hom ≫
        (α_ _ _ _).inv) ≫ (P.omegaAt l p q).hom ▷ t.coeff j =
    ((P.psi g ((P.twist h).obj (t.coeff l)) (P.factor h o)).hom ▷ P.factor g i ≫
        (α_ _ _ _).hom ≫ (P.twist g).obj ((P.twist h).obj (t.coeff l)) ◁ (P.omegaAt o p w).hom ≫
        (α_ _ _ _).inv ≫ (P.chiAt p (t.coeff l)).hom ▷ P.factor m o ≫ (α_ _ _ _).hom) ≫
      (P.factor g h ◁ (t.compareAt d u).hom ≫ (α_ _ _ _).inv) := by
  let a := t.out j
  have x : t.out j = a := rfl
  have y : g*i = a := by rw [← v,← t.mul,e,x]
  have z : m*o = a := by rw [← u,← t.mul,d,x]
  let := (P.inv a).isEquivalence_tensorRight
  have h₁ := t.compare_spec q u v w
  have h₂ := t.compare_spec e v x y
  have h₃ := (P.lineTail l).compare_spec p q d e
  have h₄ := (P.lineTail o).compare_spec p w z y
  have h₅ := t.compare_spec d u x z
  have f := lift_natural _ _ (P.pairAt y) _ _ _ _ _ h₁ (P.move_natural g (t.compareAt q u).hom)
  have b := lift_append (P.pairAt q) (t.evalAt v) (P.pairAt y) (P.pairAt e) (t.evalAt x)
    _ _ _ _ _ (P.psi_spec g (P.factor h l) (t.coeff n)) h₂
  have c := append_outer _ _ (t.evalAt x) _ _ h₃
  have j' := lift_insert (t.evalAt u) (P.pairAt w) (P.pairAt y) (P.pairAt p) (P.pairAt z)
    _ _ _ _ _ _ _ _ (P.psi_spec g ((P.twist h).obj (t.coeff l)) (P.factor h o)) h₄
    (P.chiAt_spec p (t.coeff l))
  have k' := append_inner (P.pairAt p) _ (P.pairAt d) (t.evalAt x) _ h₅
  apply (γ.component k C 1).hom_ext
  exact pentagon_cancel _ _ _ _ _ f b c j' k'

end Tail
/-- Galindo (3.1), with source and target indices determined by the factor maps. -/
theorem outer_pentagon (b : G) (p : g*h = m) (q : h*l = n) (u : l*b = o)
    (d : m*l = j) (e : g*n = j) (v : n*b = i) (w : h*o = i) :
    (P.twist g).map (P.omegaAt b q u).hom ▷ P.factor g i ≫
      ((P.psi g (P.factor h l) (P.factor n b)).hom ▷ P.factor g i ≫
        (α_ _ _ _).hom ≫ (P.twist g).obj (P.factor h l) ◁ (P.omegaAt b e v).hom ≫
        (α_ _ _ _).inv) ≫ (P.omegaAt l p q).hom ▷ P.factor j b =
    ((P.psi g ((P.twist h).obj (P.factor l b)) (P.factor h o)).hom ▷ P.factor g i ≫
        (α_ _ _ _).hom ≫ (P.twist g).obj ((P.twist h).obj (P.factor l b)) ◁ (P.omegaAt o p w).hom ≫
        (α_ _ _ _).inv ≫ (P.chiAt p (P.factor l b)).hom ▷ P.factor m o ≫ (α_ _ _ _).hom) ≫
      (P.factor g h ◁ (P.omegaAt b d u).hom ≫ (α_ _ _ _).inv) :=
  (P.lineTail b).pentagon p q u d e v w

/-- The same identity with a neutral fourth input is the modification axiom. -/
theorem omega_modification (V : D) (p : g*h = m) (q : h*l = n) (d : m*l = j) (e : g*n = j) :
    (P.twist g).map (P.chiAt q V).hom ▷ P.factor g n ≫
      ((P.psi g (P.factor h l) ((P.twist n).obj V)).hom ▷ P.factor g n ≫
        (α_ _ _ _).hom ≫ (P.twist g).obj (P.factor h l) ◁ (P.chiAt e V).hom ≫
        (α_ _ _ _).inv) ≫ (P.omegaAt l p q).hom ▷ (P.twist j).obj V =
    ((P.psi g ((P.twist h).obj ((P.twist l).obj V)) (P.factor h l)).hom ▷ P.factor g n ≫
        (α_ _ _ _).hom ≫ (P.twist g).obj ((P.twist h).obj ((P.twist l).obj V)) ◁
          (P.omegaAt l p q).hom ≫
        (α_ _ _ _).inv ≫ (P.chiAt p ((P.twist l).obj V)).hom ▷ P.factor m l ≫ (α_ _ _ _).hom) ≫
      (P.factor g h ◁ (P.chiAt d V).hom ≫ (α_ _ _ _).inv) := by
  have hχ {x y z : G} (a : x*y = z) :
      (P.neutralTail V).compareAt a rfl = P.chiAt a V := by subst z; rfl
  have H := (P.neutralTail V).pentagon p q rfl d e rfl q
  simp only [hχ] at H
  exact H

end Frame

end CatLib.FusionGrading

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 10:04:46 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.IntertwiningComposite
public import CatLib.CategoryTheory.Monoidal.Duality.Invertible

/-! # Crossed systems and coherent outer actions -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FactorTrees FactorTransport
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

/-- A group-indexed family of tensor autoequivalences and comparison data.
The identity component need not be normalized. -/
structure CrossedSystem (G D : Type*) [Group G] [Category* D] [MonoidalCategory D] where
  twist : G → D ⥤ D
  equiv (g : G) : (twist g).IsEquivalence
  core (g : G) : (twist g).CoreMonoidal
  factor : G → G → D
  inv (g h : G) : IsTensorInvertible (factor g h)
  chi (g h : G) (V : D) :
    (twist g).obj ((twist h).obj V) ⊗ factor g h ≅ factor g h ⊗ (twist (g*h)).obj V
  omega (g h l : G) :
    (twist g).obj (factor h l) ⊗ factor g (h*l) ≅ factor g h ⊗ factor (g*h) l

namespace CrossedSystem
variable {G D : Type*} [Group G] [Category* D] [MonoidalCategory D]
    (P : CrossedSystem G D) {g h l m n o i j : G}

abbrev psi (g : G) (V W : D) := ((P.core g).μIso V W).symm
abbrev psiUnit (g : G) := (P.core g).εIso.symm

def chiAt (p : g*h = m) (V : D) :
    (P.twist g).obj ((P.twist h).obj V) ⊗ P.factor g h ≅ P.factor g h ⊗ (P.twist m).obj V := by
  subst m
  exact P.chi g h V

def omegaAt (l : G) (p : g*h = m) (q : h*l = n) :
    (P.twist g).obj (P.factor h l) ⊗ P.factor g n ≅ P.factor g h ⊗ P.factor m l := by
  subst m n
  exact P.omega g h l

/-- Pseudonaturality and the modification, before imposing the four-line pentagon. -/
structure Compatible : Prop where
  natural (g h : G) {V W : D} (f : V ⟶ W) :
    ((P.twist g).map ((P.twist h).map f)) ▷ P.factor g h ≫ (P.chi g h W).hom =
      (P.chi g h V).hom ≫ P.factor g h ◁ (P.twist (g*h)).map f
  tensor (g h : G) (V W : D) :
    ((P.twist g).map (P.psi h V W).hom ≫
      (P.psi g ((P.twist h).obj V) ((P.twist h).obj W)).hom) ▷ P.factor g h ≫
      (stack (P.chi g h V) (P.chi g h W)).hom =
    (P.chi g h (V ⊗ W)).hom ≫ P.factor g h ◁ (P.psi (g*h) V W).hom
  unit (g h : G) :
    ((P.twist g).map (P.psiUnit h).hom ≫ (P.psiUnit g).hom) ▷ P.factor g h ≫
      (Intertwines.unit (P.factor g h)).hom =
    (P.chi g h (𝟙_ D)).hom ≫ P.factor g h ◁ (P.psiUnit (g*h)).hom
  modification {g h l m n j : G} (V : D) (p : g*h = m) (q : h*l = n) (d : m*l = j) (e : g*n = j) :
    (P.twist g).map (P.chiAt q V).hom ▷ P.factor g n ≫
      ((P.psi g (P.factor h l) ((P.twist n).obj V)).hom ▷ P.factor g n ≫
        (α_ _ _ _).hom ≫ (P.twist g).obj (P.factor h l) ◁ (P.chiAt e V).hom ≫
        (α_ _ _ _).inv) ≫ (P.omegaAt l p q).hom ▷ (P.twist j).obj V =
    ((P.psi g ((P.twist h).obj ((P.twist l).obj V)) (P.factor h l)).hom ▷ P.factor g n ≫
        (α_ _ _ _).hom ≫ (P.twist g).obj ((P.twist h).obj ((P.twist l).obj V)) ◁
          (P.omegaAt l p q).hom ≫
        (α_ _ _ _).inv ≫ (P.chiAt p ((P.twist l).obj V)).hom ▷ P.factor m l ≫ (α_ _ _ _).hom) ≫
      (P.factor g h ◁ (P.chiAt d V).hom ≫ (α_ _ _ _).inv)

/-- A coherent system also satisfies Galindo (3.1). -/
structure Coherent : Prop extends P.Compatible where
  pentagon {g h l m n o i j : G} (b : G) (p : g*h = m) (q : h*l = n) (u : l*b = o)
    (d : m*l = j) (e : g*n = j) (v : n*b = i) (w : h*o = i) :
    (P.twist g).map (P.omegaAt b q u).hom ▷ P.factor g i ≫
      ((P.psi g (P.factor h l) (P.factor n b)).hom ▷ P.factor g i ≫
        (α_ _ _ _).hom ≫ (P.twist g).obj (P.factor h l) ◁ (P.omegaAt b e v).hom ≫
        (α_ _ _ _).inv) ≫ (P.omegaAt l p q).hom ▷ P.factor j b =
    ((P.psi g ((P.twist h).obj (P.factor l b)) (P.factor h o)).hom ▷ P.factor g i ≫
        (α_ _ _ _).hom ≫ (P.twist g).obj ((P.twist h).obj (P.factor l b)) ◁ (P.omegaAt o p w).hom ≫
        (α_ _ _ _).inv ≫ (P.chiAt p (P.factor l b)).hom ▷ P.factor m o ≫ (α_ _ _ _).hom) ≫
      (P.factor g h ◁ (P.omegaAt b d u).hom ≫ (α_ _ _ _).inv)

end CrossedSystem

end CatLib

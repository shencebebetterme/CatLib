/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:15:25 +08:00
-/
module

public import CatLib.FusionCategory.Grading.LeftTranslationLaw
public import CatLib.TensorCategory.Extension.TranslationAction

/-!
# The two translation maps of a marked comparison

A comparison on the homogeneous category over the fixed base induces
isomorphisms with both translations. The left map preserves composition
of translations. Right coherence will follow from balancing.
-/

@[expose] public section
noncomputable section
namespace CatLib.PicardMultiplication
open CategoryTheory MonoidalCategory Functor.LaxMonoidal TensorReassociation
open scoped MonoidalLeftAction MonoidalRightAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 4096
universe u
variable {k G : Type u} [Field k] [Group G] [IsAlgClosed k]
    {B : Type (u+1)} [Category.{u} B] [FusionCategory k B]
    {P Q : PicardMultiplication k G B}
    (a : P.CoherentReassociation) (b : Q.CoherentReassociation)

/-- The data on linear functors, before constructing either module lineator. -/
structure MarkedMap where
  j : P.ProductMap Q
  [equiv (g : G) : (j.F g).IsEquivalence]
  w : j.Intertwines a.val b.val
  e : b.marking ≅ a.marking ⋙ (j.piecesComparison w).equiv.functor
  [monoidal : e.hom.IsMonoidal]

attribute [instance] MarkedMap.equiv MarkedMap.monoidal

namespace MarkedMap
variable {a b} (p : MarkedMap a b)

abbrev F (g : G) := p.j.F g
abbrev total := (p.j.piecesComparison p.w).equiv.functor
local notation "J" => total p

def s (T : B) (x : a.pieces) : (b.L T).obj ((J).obj x) ≅ (J).obj ((a.L T).obj x) :=
  BalancedMove.changeLeft (a.unitMove T) (b.unitMove T) (a.unitMark T) (b.unitMark T) (J) (p.e.app T) x

def t (T : B) (x : a.pieces) : (b.R T).obj ((J).obj x) ≅ (J).obj ((a.R T).obj x) :=
  BalancedMove.changeRight (a.unitMove T) (b.unitMove T) (a.unitMark T) (b.unitMark T) (J) (p.e.app T) x

theorem s_natural (T : B) {x y : a.pieces} (f : x ⟶ y) :
    (b.L T).map ((J).map f) ≫ (p.s T y).hom = (p.s T x).hom ≫ (J).map ((a.L T).map f) :=
  BalancedMove.changeLeft_natural (a.unitMove T) (b.unitMove T)
    (a.unitMark T) (b.unitMark T) (J) (p.e.app T) f

theorem t_natural (T : B) {x y : a.pieces} (f : x ⟶ y) :
    (b.R T).map ((J).map f) ≫ (p.t T y).hom = (p.t T x).hom ≫ (J).map ((a.R T).map f) :=
  BalancedMove.changeRight_natural (a.unitMove T) (b.unitMove T)
    (a.unitMark T) (b.unitMark T) (J) (p.e.app T) f

theorem s_map {T S : B} (f : T ⟶ S) (x : a.pieces) :
    Q.leftActMap f ((J).obj x) ≫ (p.s S x).hom =
      (p.s T x).hom ≫ (J).map (P.leftActMap f x) :=
  BalancedMove.changeLeft_map (J) (a.unitMove T) (a.unitMove S) (b.unitMove T) (b.unitMove S)
    (a.unitMark T) (a.unitMark S) (b.unitMark T) (b.unitMark S) (p.e.app T) (p.e.app S)
    (a.marking.map f) (b.marking.map f) (p.e.hom.naturality f)
    (P.leftActMap f) (Q.leftActMap f) (a.left_natural f) (b.left_natural f) x

theorem s_assoc (T S : B) (x : a.pieces) :
    (b.L T).map (p.s S x).hom ≫ (p.s T ((a.L S).obj x)).hom ≫ (J).map (P.leftActComp T S x) =
    Q.leftActComp T S ((J).obj x) ≫ (p.s (T ⊗ S) x).hom :=
  BalancedMove.changeLeft_assoc (J) (a.unitMove T) (a.unitMove S) (a.unitMove (T ⊗ S))
    (b.unitMove T) (b.unitMove S) (b.unitMove (T ⊗ S)) (a.unitMark T) (a.unitMark S)
    (a.unitMark (T ⊗ S)) (b.unitMark T) (b.unitMark S) (b.unitMark (T ⊗ S))
    (p.e.app T) (p.e.app S) (p.e.app (T ⊗ S)) (μ a.marking T S) (μ b.marking T S)
    (p.monoidal.tensor T S) (P.leftActComp T S) (Q.leftActComp T S)
    (a.left_assoc T S) (b.left_assoc T S) x

end MarkedMap
end CatLib.PicardMultiplication

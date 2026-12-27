/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:51:36 +08:00
-/
module

public import CatLib.AlgebraicTopology.CategoricalGroup.Diagram

@[expose] public section

/-!
# Restricting a presentation of a categorical group

For example, the Picard group keeps just the positive bimodules and
the pairings respecting their actions. The scalar and the pentagon
are inherited from the Brauer–Picard presentation.
-/

noncomputable section
namespace CatLib.CategoricalGroup.Products

open CategoryTheory MonoidalCategory
universe u v u' v' w b c b' c'
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {E : Type u'} [Category.{v'} E] [MonoidalCategory E] {A : Type w} [CommGroup A]
    (S : Products.{v,u,w,b,c} C A) (T : Products.{v',u',w,b',c'} E A)

/-- Forgetting structure on the three kinds of labels. -/
structure Map where
  obj : C → E
  pairing {X Y Z : C} : S.Pairing X Y Z → T.Pairing (obj X) (obj Y) (obj Z)
  cell {X Y Z L R P : C} {a : S.Pairing X Y L} {d : S.Pairing L Z P}
      {g : S.Pairing Y Z R} {e : S.Pairing X R P} :
    S.Cell a d g e → T.Cell (pairing a) (pairing d) (pairing g) (pairing e)
  act {X Y Z L R P : C} {a : S.Pairing X Y L} {d : S.Pairing L Z P}
      {g : S.Pairing Y Z R} {e : S.Pairing X R P} (r : A) (x : S.Cell a d g e) :
    cell (S.act r x) = T.act r (cell x)

namespace Map
variable {S T} (F : Map S T) (D : Pentagon T)

def pre {ι : Type} [LinearOrder ι] (x : PreSimplex S ι) : PreSimplex T ι where
  edge i j p := F.obj (x.edge i j p)
  triangle p q := F.pairing (x.triangle p q)
  tetrahedron p q r := F.cell (x.tetrahedron p q r)

theorem pre_rescale {ι : Type} [LinearOrder ι] (x : PreSimplex S ι)
    (β : ι → ι → ι → ι → A) : F.pre (x.rescale β) = (F.pre x).rescale β := by
  dsimp only [pre,PreSimplex.rescale]
  simp only [F.act]

/-- Inherit the obstruction scalar and both its identities. -/
def induced : Pentagon S where
  defect x := D.defect (F.pre x)
  pullback x f := D.pullback (F.pre x) f
  cocycle x := D.cocycle (F.pre x)
  rescale {_} _ x β {_ _ _ _ _} p q r s := by
    rw [pre_rescale]
    exact D.rescale (F.pre x) β p q r s

def simplex {ι : Type} [LinearOrder ι] (x : (F.induced D).Simplex ι) : D.Simplex ι :=
  ⟨F.pre x.toPre,x.pentagon⟩

open Pentagon

/-- View a diagram as a diagram of the underlying products. -/
def diagram {J : Type*} [Category* J] (x : (F.induced D).Diagram J) : D.Diagram J where
  obj f := F.obj (x.obj f)
  comp p := F.pairing (x.comp p)
  assoc p q r s := F.cell (x.assoc p q r s)
  coherent := x.coherent

theorem diagram_comap {J : Type*} [Category* J] {I : Type*} [Category* I]
    (x : (F.induced D).Diagram J) (f : I ⥤ J) :
    (F.diagram D x).comap f = F.diagram D (x.comap f) := rfl

end Map
end CatLib.CategoricalGroup.Products

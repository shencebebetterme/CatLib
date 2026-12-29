/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:30:40 +08:00
-/
module

public import CatLib.AlgebraicTopology.CategoricalGroup.Diagram

/-! # Diagrams on a linearly ordered set of vertices
-/

@[expose] public section
noncomputable section
namespace CatLib.CategoricalGroup

open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

universe u v w b c
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {A : Type w} [CommGroup A]
    {S : Products.{v,u,w,b,c} C A}

variable {ι : Type} [LinearOrder ι] {D : Pentagon S}

/-- Regard a frame as a diagram indexed by its vertex order. -/
def SimplexFrame.asDiagram (x : SimplexFrame S ι) : Pentagon.DiagramFrame S ι where
  obj f := x.edge _ _ (leOfHom f)
  comp {_ _ _} {f g _} _ := x.triangle (leOfHom f) (leOfHom g)

/-- A simplex as a coherent diagram on its vertex order. -/
def Pentagon.Simplex.asDiagram (y : D.Simplex ι) : D.Diagram ι where
  toDiagramFrame := y.toFrame.asDiagram
  assoc {_ _ _ _} {f g l _ _ _} _ _ _ _ :=
    y.tetrahedron (leOfHom f) (leOfHom g) (leOfHom l)
  coherent {_} σ {_ _ _ _ _} p q r s := by
    let f : _ →o ι := ⟨σ.obj,fun _ _ h => leOfHom (σ.map (homOfLE h))⟩
    exact (D.pullback y.toPre f p q r s).trans
      (y.pentagon (f.monotone p) (f.monotone q) (f.monotone r) (f.monotone s))

theorem Pentagon.Simplex.asDiagram_simplex {n : ℕ} (y : D.Simplex (Fin (n+1))) :
    y.asDiagram.simplex (𝟭 (Fin (n+1))) = y := rfl

end CatLib.CategoricalGroup

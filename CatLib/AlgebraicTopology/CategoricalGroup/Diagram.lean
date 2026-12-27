/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.AlgebraicTopology.CategoricalGroup.Reindex
public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve

@[expose] public section

/-! # Diagrams in the categorical group with chosen representatives

A chain gives a simplex before checking coherence. The coherence condition
is exactly the same pentagon used to define the target nerve. In particular
there is no separate presentation of the equation for diagrams.
-/

noncomputable section
namespace CatLib.CategoricalGroup
open CategoryTheory MonoidalCategory

universe v u w b c

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {A : Type w} [CommGroup A]
variable {S : Products.{v,u,w,b,c} C A}
  {D : Pentagon S}
  {ι κ : Type} [LinearOrder ι] [LinearOrder κ]

open Simplicial Opposite

namespace Pentagon

universe t r

variable (S) in
/-- A label on each arrow and a multiplication on each triangle. -/
structure DiagramFrame (J : Type t) [Category.{r} J] where
  obj {a b : J} (f : a ⟶ b) : C
  comp {a b c : J} {f : a ⟶ b} {g : b ⟶ c} {h : a ⟶ c} (p : f ≫ g = h) :
    S.Pairing (obj f) (obj g) (obj h)

/-- Restriction of the labels and multiplications to a new indexing category. -/
def DiagramFrame.comap {J : Type t} [Category.{r} J] (x : DiagramFrame S J)
    {I : Type*} [Category* I] (F : I ⥤ J) : DiagramFrame S I where
  obj f := x.obj (F.map f)
  comp p := x.comp ((F.map_comp _ _).symm.trans (congrArg F.map p))

variable (S) in
/-- A diagram with a chosen associator on each tetrahedron. -/
structure DiagramData (J : Type t) [Category.{r} J] extends DiagramFrame S J where
  assoc {a b c d : J} {f : a ⟶ b} {g : b ⟶ c} {l : c ⟶ d} {fg : a ⟶ c} {gl : b ⟶ d} {m : a ⟶ d}
    (p : f ≫ g = fg) (q : g ≫ l = gl) (p' : fg ≫ l = m) (q' : f ≫ gl = m) :
    S.Cell (comp p) (comp p') (comp q) (comp q')

namespace DiagramData

variable {J : Type t} [Category.{r} J] (x : DiagramData S J)

theorem map_comp {n : ℕ} (σ : ComposableArrows J n) {i j l : Fin (n + 1)} (p : i ≤ j)
    (q : j ≤ l) : σ.map (homOfLE p) ≫ σ.map (homOfLE q) = σ.map (homOfLE (p.trans q)) :=
  (σ.map_comp (homOfLE p) (homOfLE q)).symm

/-- Read off the labels on a chain, including its degeneracies. -/
def onChain {n : ℕ} (σ : ComposableArrows J n) : PreSimplex S (Fin (n + 1)) where
  edge _ _ p := x.obj (σ.map (homOfLE p))
  triangle p q := x.comp (map_comp σ p q)
  tetrahedron p q r := x.assoc (map_comp σ p q) (map_comp σ q r)
    (map_comp σ (p.trans q) r) (map_comp σ p (q.trans r))

/-- The pentagon on every chain. -/
def Coherent (D : Pentagon S) : Prop :=
  ∀ {n : ℕ} (σ : ComposableArrows J n) {i j l m o : Fin (n + 1)},
    i ≤ j → j ≤ l → l ≤ m → m ≤ o → D.defect (x.onChain σ) i j l m o = 1

/-- Restriction along a functor of indexing categories. -/
def comap {I : Type*} [Category* I] (F : I ⥤ J) : DiagramData S I where
  toDiagramFrame := x.toDiagramFrame.comap F
  assoc _ _ _ _ := x.assoc _ _ _ _

theorem ext' {Y Y' : DiagramData S J} (ho : ∀ {a b : J} (f : a ⟶ b), Y.obj f = Y'.obj f)
    (hc : ∀ {a b c : J} {f : a ⟶ b} {g : b ⟶ c} {h : a ⟶ c} (p : f ≫ g = h),
      HEq (Y.comp p) (Y'.comp p))
    (ha : ∀ {a b c d : J} {f : a ⟶ b} {g : b ⟶ c} {l : c ⟶ d} {fg : a ⟶ c} {gl : b ⟶ d}
      {m : a ⟶ d} (p : f ≫ g = fg) (q : g ≫ l = gl) (p' : fg ≫ l = m) (q' : f ≫ gl = m),
      HEq (Y.assoc p q p' q') (Y'.assoc p q p' q')) : Y = Y' := by
  obtain ⟨⟨o, c⟩, a⟩ := Y
  obtain ⟨⟨o', c'⟩, a'⟩ := Y'
  obtain rfl : @o = @o' := funext fun _ => funext fun _ => funext fun f => ho f
  obtain rfl : @c = @c' := by
    funext _ _ _ _ _ _ p
    exact eq_of_heq (hc p)
  obtain rfl : @a = @a' := by
    funext _ _ _ _ _ _ _ _ _ _ p q p' q'
    exact eq_of_heq (ha p q p' q')
  rfl

end DiagramData

variable (D) in
/-- A diagram whose associators satisfy the pentagon. -/
structure Diagram (J : Type t) [Category.{r} J] extends DiagramData S J where
  coherent : toDiagramData.Coherent D

namespace Diagram
open DiagramData
variable {J : Type t} [Category.{r} J] (x : D.Diagram J)

/-- Restrict the diagram along a functor. -/
def comap {I : Type*} [Category* I] (F : I ⥤ J) : D.Diagram I where
  toDiagramData := x.toDiagramData.comap F
  coherent σ _ _ _ _ _ p q r s := x.coherent (σ ⋙ F) p q r s

def simplex {n : ℕ} (σ : ComposableArrows J n) : D.Simplex (Fin (n + 1)) where
  toPreSimplex := x.onChain σ
  pentagon p q r s := x.coherent σ p q r s

theorem toDiagramData_injective :
    Function.Injective (toDiagramData (D := D) (J := J)) := by
  rintro ⟨y, h⟩ ⟨y', h'⟩ (e : y = y')
  subst e
  rfl

theorem ext' {Y Y' : D.Diagram J} (ho : ∀ {a b : J} (f : a ⟶ b), Y.obj f = Y'.obj f)
    (hc : ∀ {a b c : J} {f : a ⟶ b} {g : b ⟶ c} {h : a ⟶ c} (p : f ≫ g = h),
      HEq (Y.comp p) (Y'.comp p))
    (ha : ∀ {a b c d : J} {f : a ⟶ b} {g : b ⟶ c} {l : c ⟶ d} {fg : a ⟶ c} {gl : b ⟶ d}
      {m : a ⟶ d} (p : f ≫ g = fg) (q : g ≫ l = gl) (p' : fg ≫ l = m) (q' : f ≫ gl = m),
      HEq (Y.assoc p q p' q') (Y'.assoc p q p' q')) : Y = Y' := by
  exact toDiagramData_injective (DiagramData.ext' ho hc ha)

end Diagram

namespace Diagram
variable {J : Type} [Category.{max u b c} J] (x : D.Diagram J)

/-- The simplicial map determined by a coherent diagram. -/
def toMap : CategoryTheory.nerve J ⟶ D.nerve where
  app _ := ↾fun σ => x.simplex σ
  naturality _ _ _ := by
    ext σ
    rfl

end Diagram

end Pentagon
end CatLib.CategoricalGroup

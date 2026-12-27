/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.CategoryTheory.Monoidal.InvertibleObjects
public import Mathlib.AlgebraicTopology.SimplicialSet.Basic
public import Mathlib.Tactic.FinCases

@[expose] public section

noncomputable section
namespace CatLib.CategoricalGroup
open CategoryTheory MonoidalCategory

universe v u w b c

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {A : Type w} [CommGroup A]

/-- A presentation of the products in a categorical group. We retain
representatives of multiplication arrows and of their reassociations.
Hence different choices of relative products can be compared in one
simplicial set. -/
structure Products (C : Type u) [Category.{v} C] [MonoidalCategory C]
    (A : Type w) [CommGroup A] where
  group : IsCategoricalGroup C
  Pairing : C → C → C → Type b
  hom {X Y Z : C} : Pairing X Y Z → (X ⊗ Y ⟶ Z)
  onto {X Y Z : C} (f : X ⊗ Y ⟶ Z) : ∃ t, hom t = f
  Cell {X Y Z L R T : C} : Pairing X Y L → Pairing L Z T → Pairing Y Z R → Pairing X R T → Type c
  square {X Y Z L R T : C} (a : Pairing X Y L) (d : Pairing L Z T)
      (g : Pairing Y Z R) (e : Pairing X R T) :
    Nonempty (Cell a d g e) ↔
      hom a ▷ Z ≫ hom d = (α_ X Y Z).hom ≫ X ◁ hom g ≫ hom e
  act {X Y Z L R T : C} {a : Pairing X Y L} {d : Pairing L Z T}
      {g : Pairing Y Z R} {e : Pairing X R T} : A → Cell a d g e → Cell a d g e
  act_mul {X Y Z L R T : C} {a : Pairing X Y L} {d : Pairing L Z T}
      {g : Pairing Y Z R} {e : Pairing X R T}
      (g₁ g₂ : A) (x : Cell a d g e) : act (g₁ * g₂) x = act g₁ (act g₂ x)
  act_one {X Y Z L R T : C} {a : Pairing X Y L} {d : Pairing L Z T}
      {g : Pairing Y Z R} {e : Pairing X R T} (x : Cell a d g e) : act 1 x = x
  act_transitive {X Y Z L R T : C} {a : Pairing X Y L} {d : Pairing L Z T}
      {g : Pairing Y Z R} {e : Pairing X R T} (x y : Cell a d g e) : ∃! z, act z x = y

variable {S : Products.{v,u,w,b,c} C A}
  {ι κ : Type} [LinearOrder ι] [LinearOrder κ]

variable (S ι) in
/-- The objects on the pairs and the composites on the triples of a simplex. -/
structure SimplexFrame where
  /-- The object on an edge. -/
  edge (i j : ι) (h : i ≤ j) : C
  /-- The composite on a triangle. -/
  triangle {i j l : ι} (p : i ≤ j) (q : j ≤ l) :
    S.Pairing (edge i j p) (edge j l q) (edge i l (p.trans q))

/-- The associativity isomorphisms possible on a quadruple of vertices of a frame. -/
abbrev SimplexFrame.Tetrahedron (x : SimplexFrame S ι) {i j l m : ι} (p : i ≤ j) (q : j ≤ l)
    (r : l ≤ m) :=
  S.Cell (x.triangle p q) (x.triangle (p.trans q) r) (x.triangle q r) (x.triangle p (q.trans r))

variable (S ι) in
/-- The data of a simplex, the pentagon not required. -/
structure PreSimplex extends SimplexFrame S ι where
  /-- The isomorphism on a tetrahedron. -/
  tetrahedron {i j l m : ι} (p : i ≤ j) (q : j ≤ l) (r : l ≤ m) :
    toSimplexFrame.Tetrahedron p q r

/-- The frame pulled back along a monotone map of vertices. -/
def SimplexFrame.pullback (x : SimplexFrame S κ) (f : ι →o κ) : SimplexFrame S ι where
  edge i j p := x.edge (f i) (f j) (f.monotone p)
  triangle p q := x.triangle (f.monotone p) (f.monotone q)

/-- The data of a simplex pulled back along a monotone map of vertices. -/
def PreSimplex.pullback (x : PreSimplex S κ) (f : ι →o κ) : PreSimplex S ι where
  toSimplexFrame := x.toSimplexFrame.pullback f
  tetrahedron p q r := x.tetrahedron (f.monotone p) (f.monotone q) (f.monotone r)

/-- Frames are equal when their objects are and their composites are. -/
theorem SimplexFrame.ext' {x y : SimplexFrame S ι} (he : x.edge = y.edge)
    (ht : ∀ {i j l : ι} (p : i ≤ j) (q : j ≤ l), HEq (x.triangle p q) (y.triangle p q)) :
    x = y := by
  obtain ⟨e, t⟩ := x
  obtain ⟨e', t'⟩ := y
  subst he
  congr 1
  funext i j l p q
  exact eq_of_heq (ht p q)

/-- Equal frames with equal associativity isomorphisms give the same data. -/
theorem PreSimplex.ext' {x y : PreSimplex S ι} (hf : x.toSimplexFrame = y.toSimplexFrame)
    (ht : ∀ {i j l m : ι} (p : i ≤ j) (q : j ≤ l) (r : l ≤ m),
      HEq (x.tetrahedron p q r) (y.tetrahedron p q r)) :
    x = y := by
  obtain ⟨f, a⟩ := x
  obtain ⟨f', a'⟩ := y
  subst hf
  congr 1
  funext i j l m p q r
  exact eq_of_heq (ht p q r)

/-- Rescale the associativity isomorphisms without changing any products. -/
def PreSimplex.rescale (x : PreSimplex S ι) (β : ι → ι → ι → ι → A) : PreSimplex S ι where
  toSimplexFrame := x.toSimplexFrame
  tetrahedron {i j l m} p q r := S.act (β i j l m) (x.tetrahedron p q r)

/-- The scalar discrepancy between the two routes round a pentagon.
The six faces of a 5-simplex satisfy the cocycle equation. -/
structure Pentagon (S : Products.{v,u,w,b,c} C A) where
  defect {ι : Type} [LinearOrder ι] : PreSimplex S ι → ι → ι → ι → ι → ι → A
  pullback {ι κ : Type} [LinearOrder ι] [LinearOrder κ] (x : PreSimplex S κ)
      (f : ι →o κ) {i j l m n : ι} (_ : i ≤ j) (_ : j ≤ l) (_ : l ≤ m) (_ : m ≤ n) :
    defect (x.pullback f) i j l m n = defect x (f i) (f j) (f l) (f m) (f n)
  cocycle {ι : Type} [LinearOrder ι] (x : PreSimplex S ι) {i₀ i₁ i₂ i₃ i₄ i₅ : ι}
      (_ : i₀ ≤ i₁) (_ : i₁ ≤ i₂) (_ : i₂ ≤ i₃) (_ : i₃ ≤ i₄) (_ : i₄ ≤ i₅) :
    defect x i₀ i₂ i₃ i₄ i₅ * defect x i₀ i₁ i₂ i₄ i₅ * defect x i₀ i₁ i₂ i₃ i₄ =
      defect x i₁ i₂ i₃ i₄ i₅ * defect x i₀ i₁ i₃ i₄ i₅ * defect x i₀ i₁ i₂ i₃ i₅
  rescale {ι : Type} [LinearOrder ι] (x : PreSimplex S ι) (β : ι → ι → ι → ι → A)
      {i j l m n : ι} (_ : i ≤ j) (_ : j ≤ l) (_ : l ≤ m) (_ : m ≤ n) :
    defect (x.rescale β) i j l m n = defect x i j l m n *
      (β i l m n * β i j l n / (β j l m n * β i j m n * β i j l m))

variable (D : Pentagon S)

/-- A simplex has an edge object, triangular products and tetrahedral
reassociations subject to the pentagon. Vertices need not be strict units. -/
structure Pentagon.Simplex (ι : Type) [LinearOrder ι] extends PreSimplex S ι where
  pentagon {i j l m n : ι} (_ : i ≤ j) (_ : j ≤ l) (_ : l ≤ m) (_ : m ≤ n) :
    D.defect toPreSimplex i j l m n = 1

namespace Pentagon
variable {D} in
abbrev Simplex.toPre (x : D.Simplex ι) := x.toPreSimplex
variable {D} in
abbrev Simplex.toFrame (x : D.Simplex ι) := x.toSimplexFrame

variable {D} in
theorem Simplex.toPre_injective :
    Function.Injective (Simplex.toPre (D := D) : D.Simplex ι → _) := by
  rintro ⟨x,h⟩ ⟨y,k⟩ (e : x = y)
  subst y
  rfl

def Simplex.pullback (x : D.Simplex κ) (f : ι →o κ) : D.Simplex ι where
  toPreSimplex := x.toPre.pullback f
  pentagon p q r s := (D.pullback _ f p q r s).trans
    (x.pentagon (f.monotone p) (f.monotone q) (f.monotone r) (f.monotone s))

/-- The nerve with the given pentagon equation. -/
def nerve : SSet.{max u b c} where
  obj n := D.Simplex (Fin (n.unop.len + 1))
  map f := ↾fun x => x.pullback D f.unop.toOrderHom

end Pentagon
end CatLib.CategoricalGroup

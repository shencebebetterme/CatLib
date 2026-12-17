/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Horizontal.Summand
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Horizontal.ForwardTable
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Horizontal.BackwardTable
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Horizontal.X5
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Horizontal.X6

/-! # Horizontal translations over the principal connection

Forward and backward elementary crossings use the two shadings of
connection57.json. The other translations are specified only at the
root, together with lifting of maps on that fibre. In particular no
reduced crossing data are part of the hypotheses.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.Horizontal
open CategoryTheory Connection Flat
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

variable {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C]
    {V : Vertex → C} {X Y G Z : C ⥤ C}
    {χ : G ⋙ X ≅ X ⋙ G} {ψ : G ⋙ Y ≅ Y ⋙ G} {ζ : G ⋙ Z ≅ Z ⋙ G}
    {d : Size} {g : Vertical V G edge}

/-- The two matrix directions, stated only on genuine vertical edges. -/
def Displays {h : Connection.Horizontal V X d} (c : Crossing ℂ h g χ)
    (D : ∀ x y v z, Mat (d x y) (d v z))
    (E : ∀ x y v z, Mat (d v z) (d x y)) : Prop :=
  ∀ x y v z, edge x v → edge y z →
    Matrix.of (c.D x y v z) = (D x y v z).val ∧ Matrix.of (c.E x y v z) = (E x y v z).val

/-- Identification of an abstract horizontal translation by evaluation
at the root and lifting of split pairs into the ambient composite. -/
structure Endpoint (V : Vertex → C) (w : Vertex)
    (χ : G ⋙ X ≅ X ⋙ G) (ζ : G ⋙ Z ≅ Z ⋙ G) where
  iso : Z.obj (V 0) ≅ V w
  lift : SplitsAt (V 0) χ ζ

/-- The horizontal system. Only the two elementary arrows carry any
chosen edge bases. Further horizontal tags use the vertex numbering of
the connection, so that tags 1 and 4 refer to X6 and X5 respectively. -/
structure System (g : Vertical V G edge) where
  basis : Basis ℂ V
  L : Vertex → C ⥤ C
  add : ∀ i, (L i).Additive
  lin : ∀ i, (L i).Linear ℂ
  κ : ∀ i, G ⋙ L i ≅ L i ⋙ G
  B : C ⥤ C
  bAdd : B.Additive
  bLin : B.Linear ℂ
  β : G ⋙ B ≅ B ⋙ G
  hA : Connection.Horizontal V (L 14) Forward.d
  hB : Connection.Horizontal V B Backward.d
  cA : Crossing ℂ hA g (κ 14)
  cB : Crossing ℂ hB g β
  cellsA : Displays cA Forward.D Forward.E
  cellsB : Displays cB Backward.D Backward.E
  to2 : Endpoint V 2 (joinIso (κ 14) β) (κ 2)
  to15 : Endpoint V 15 (joinIso (κ 2) (κ 14)) (κ 15)
  to1 : Endpoint V 1 (joinIso (κ 15) β) (κ 1)
  to18 : Endpoint V 18 (joinIso (κ 1) (κ 14)) (κ 18)
  to4 : Endpoint V 4 (joinIso (κ 18) β) (κ 4)

/-- A tag in a category whose evaluation at the root is fully faithful.
The comparison isomorphism identifies the actual composite functor with
its horizontal tag and must itself commute with the crossing. -/
def Endpoint.of_evaluation {K : Type*} [Category* K]
    (H : K ⥤ C ⥤ C) (k : ∀ t, G ⋙ H.obj t ≅ H.obj t ⋙ G)
    (maps : ∀ {a b : K} (f : a ⟶ b), Factors.Compatible (H.map f) (k a) (k b))
    (ff : (H ⋙ (evaluation C C).obj (V 0)).FullyFaithful)
    (a b : K) (w : Vertex) (e : (H.obj b).obj (V 0) ≅ V w)
    (j : X ≅ H.obj a) (compat : Factors.Compatible j.hom χ (k a)) :
    Endpoint V w χ (k b) :=
  ⟨e,SplitsAt.of_iso j compat (SplitsAt.of_evaluation H k maps ff a b)⟩

/-- Existence of a basis displaying the specified crossing. -/
def HasBlocks (g : Vertical V G edge) (χ : G ⋙ X ≅ X ⋙ G)
    (D : ∀ x y v z, Mat (d x y) (d v z))
    (E : ∀ x y v z, Mat (d v z) (d x y)) : Prop :=
  ∃ h : Connection.Horizontal V X d, ∃ c : Crossing ℂ h g χ, Displays c D E

end CatLib.MoritaClassification.Horizontal

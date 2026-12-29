/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:24:36 +08:00
-/
module

public import CatLib.AlgebraicTopology.CategoricalGroup.PentagonNormalization
public import CatLib.CategoryTheory.Monoidal.FourthCohomology

/-! # A fourth cocycle from a presentation over a monoidal nerve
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

open MonoidalSimplex
variable {M : Type*} [Category* M] [MonoidalCategory M]
    {n : ℕ} (D : Pentagon S)

/-- Represent the edges and triangles of a monoidal nerve in a
categorical group with actual products. -/
structure NerveFrame (M : Type*) [Category* M] [MonoidalCategory M]
    (S : Products C A) where
  obj : M → C
  product : ∀ {X Y Z : M}, (X ⊗ Y ⟶ Z) → S.Pairing (obj X) (obj Y) (obj Z)

namespace NerveFrame

variable {P : NerveFrame M S}

/-- The actual frame of representatives over a simplex. -/
def frame (P : NerveFrame M S) (x : MonoidalSimplex M n) : SimplexFrame S (Fin (n+1)) where
  edge _ _ p := P.obj (x.edge p)
  triangle p q := P.product (x.triangle p q)

/-- A choice of a comparison on every associative tetrahedron,
without any pentagon assumption. -/
structure Section (P : NerveFrame M S) where
  fill : ∀ {X Y Z L R T : M} (a : X ⊗ Y ⟶ L) (b : L ⊗ Z ⟶ T)
      (c : Y ⊗ Z ⟶ R) (d : X ⊗ R ⟶ T),
    a ▷ Z ≫ b = (α_ X Y Z).hom ≫ X ◁ c ≫ d →
      S.Cell (P.product a) (P.product b) (P.product c) (P.product d)

namespace Section
variable (s : P.Section)

/-- Lift any simplex through the three-skeleton. -/
def pre (x : MonoidalSimplex M n) : PreSimplex S (Fin (n+1)) where
  toSimplexFrame := P.frame x
  tetrahedron p q r := s.fill _ _ _ _ (x.square p q r)

/-- The obstruction cochain is the short pentagon path divided by the long one. -/
def phase (x : MonoidalSimplex M 4) : A := D.defect (s.pre x) 0 1 2 3 4

theorem phase_face (x : MonoidalSimplex M 5) (i : Fin 6) :
    s.phase D (x.face i) = D.defect (s.pre x) (i.succAbove 0) (i.succAbove 1)
      (i.succAbove 2) (i.succAbove 3) (i.succAbove 4) :=
  D.pullback (s.pre x) i.succAboveOrderEmb.toOrderHom
    (by decide : (0 : Fin 5) ≤ 1) (by decide : (1 : Fin 5) ≤ 2)
    (by decide : (2 : Fin 5) ≤ 3) (by decide : (3 : Fin 5) ≤ 4)

theorem isCocycle : IsCocycle₄ (s.phase D) := by
  intro x
  simp only [s.phase_face]
  exact (D.cocycle (s.pre x) (by decide : (0 : Fin 6) ≤ 1) (by decide : (1 : Fin 6) ≤ 2)
    (by decide : (2 : Fin 6) ≤ 3) (by decide : (3 : Fin 6) ≤ 4)
    (by decide : (4 : Fin 6) ≤ 5)).symm

/-- The obstruction over the whole monoidal nerve. -/
def κ₄ : FourthCohomology M A := (s.isCocycle D).cls

end Section

/-- A simplex in the pullback of the actual coherent nerve to the
specified representatives. All its pentagons hold, including those
with repeated vertices. -/
abbrev Lift (P : NerveFrame M S) (n : ℕ) :=
  Σ x : MonoidalSimplex M n, {y : D.Simplex (Fin (n+1)) // y.toFrame = P.frame x}

namespace Lift

variable {D}

/-- The face maps are induced by the face maps of the two nerves. -/
def face (y : P.Lift D (n+1)) (i : Fin (n+2)) : P.Lift D n :=
  ⟨y.1.face i, y.2.val.pullback D i.succAboveOrderEmb.toOrderHom,
    congrArg (·.pullback i.succAboveOrderEmb.toOrderHom) y.2.property⟩

end Lift
end NerveFrame

end CatLib.CategoricalGroup

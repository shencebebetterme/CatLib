/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:31:52 +08:00
-/
module

public import CatLib.FusionCategory.Grading.PicardSectorComparison
public import CatLib.FusionCategory.Grading.PicardNerveProducts

/-! # The Picard nerve with arbitrary sector labels
-/

@[expose] public section
noncomputable section
namespace CatLib.PicardModule

open CategoryTheory MonoidalCategory Functor.LaxMonoidal
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
set_option maxRecDepth 5200
set_option synthInstance.maxSize 4096
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type (u+1)} [Category.{u} C] [BraidedFusionCategory k C]

open CategoricalGroup MonoidalSimplex
attribute [local instance] positiveMonoidal
variable (nd : IsMugerNondegenerate C) {B : Type*} [Category* B] [MonoidalCategory B]
    (F : B ⥤ PicardModule k C) [@Functor.Monoidal _ _ _ _ _ (monoidal k C nd) F] {n : ℕ}
local notation "Δ" => pentagon k C
local notation "Ω" => BrauerPicard.pentagon k C

/-- A product on labelled sectors maps to the specified base triangle. -/
def CarriesTriangle {X Y Z : B} {M N L : PicardModule k C}
    (v : X ⊗ Y ⟶ Z) (t : Pairing M N L)
    (e : F.obj X ⟶ M) (d : F.obj Y ⟶ N) (a : F.obj Z ⟶ L) : Prop :=
  letI := monoidal k C nd
  (μ F X Y ≫ F.map v) ≫ a = (e ⊗ₘ d) ≫ sectorHom nd t

/-- A weakly unital Picard simplex with every edge labelled in the base.
Both the representatives and the chosen identifications are retained.
The square says exactly that each balanced pairing carries its label. -/
structure LabelledSimplex (n : ℕ) where
  base : MonoidalSimplex B n
  source : (Δ).Simplex (Fin (n+1))
  name : ∀ {i j : Fin (n+1)} (p : i ≤ j), F.obj (base.edge p) ⟶ source.edge i j p
  square : ∀ {i j l : Fin (n+1)} (p : i ≤ j) (q : j ≤ l),
    CarriesTriangle nd F (base.triangle p q) (source.triangle p q)
      (name p) (name q) (name (p.trans q))

namespace LabelledSimplex
variable {nd F}

/-- Pull the entire diagram and its labels back along a vertex map. -/
def reindex {m : ℕ}
    (x : LabelledSimplex nd F n) (f : Fin (m+1) →o Fin (n+1)) :
    LabelledSimplex nd F m where
  base := x.base.reindex f
  source := x.source.pullback Δ f
  name p := x.name (f.monotone p)
  square p q := x.square (f.monotone p) (f.monotone q)

def face (y : LabelledSimplex nd F (n+1)) (i : Fin (n+2)) : LabelledSimplex nd F n :=
  y.reindex i.succAboveOrderEmb.toOrderHom

/-- Scalar multiplication on the unique strict tetrahedron. -/
def scale (y : LabelledSimplex nd F 3) (z : kˣ) : LabelledSimplex nd F 3 :=
  { y with source := y.source.scale z }

/-- The coboundary of a lifted cochain on an actual four-simplex. -/
def boundary (u : LabelledSimplex nd F 3 → kˣ) (y : LabelledSimplex nd F 4) : kˣ :=
  (u (y.face 0) * u (y.face 2) * u (y.face 4)) / (u (y.face 1) * u (y.face 3))

end LabelledSimplex

/-- The fourth invariant of the projection from all labelled Picard
simplices, with no fixed representatives on edges or triangles. -/
def IsFourthKInvariant (κ : FourthCohomology B kˣ) : Prop :=
  ∃ (ω : MonoidalSimplex B 4 → kˣ) (h : IsCocycle₄ ω) (u : LabelledSimplex nd F 3 → kˣ),
    h.cls = κ ∧ (∀ y, LabelledSimplex.boundary u y = ω y.base) ∧
      ∀ y z, u (y.scale z) = z * u y

end CatLib.PicardModule

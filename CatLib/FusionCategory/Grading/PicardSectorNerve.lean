/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:43:20 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.NerveSSet
public import CatLib.FusionCategory.Grading.PicardNerveProjection

/-! # The simplicial projection of labelled Picard sectors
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
variable (nd : IsMugerNondegenerate C) {B : Type (u+1)} [Category.{u+1} B] [MonoidalCategory B]
    (F : B ⥤ PicardModule k C) [@Functor.Monoidal _ _ _ _ _ (monoidal k C nd) F] {n : ℕ}
local notation "Δ" => pentagon k C
local notation "Ω" => BrauerPicard.pentagon k C

open Simplicial Opposite

/-- The full sector nerve with all names for each edge. -/
def sectorNerve : SSet.{u+2} where
  obj n := LabelledSimplex nd F n.unop.len
  map f := ↾fun x => x.reindex f.unop.toOrderHom

/-- Forgetting the names retains the entire actual Picard simplex. -/
def forgetNames : sectorNerve nd F ⟶ nerve k C where
  app _ := ↾fun x => x.source

/-- Projection to the classifying nerve of the base groupoid. The
universe lift only accounts for the size of the Picard objects. -/
def projection :
    sectorNerve nd F ⟶ SSet.uliftFunctor.{u+2}.obj (MonoidalSimplex.nerve B) where
  app _ := ↾fun x => ULift.up x.base

theorem sectorNerve_δ (i : Fin (n+2)) (x : LabelledSimplex nd F (n+1)) :
    (sectorNerve nd F).δ i x = x.face i := rfl

theorem forgetNames_surjective [F.Full] [F.Faithful] [F.EssSurj] (n : ℕ) :
    Function.Surjective ((forgetNames nd F).app (op ⦋n⦌)) :=
  fun y => label_surjective nd F y

/-- The transgression formula is precisely the alternating product on
the simplicial faces, with the cocycle evaluated after projection. -/
theorem isFourthKInvariant_iff_simplicial (κ : FourthCohomology B kˣ) :
    IsFourthKInvariant nd F κ ↔
      ∃ (ω : MonoidalSimplex B 4 → kˣ) (h : IsCocycle₄ ω)
        (u : (sectorNerve nd F) _⦋3⦌ → kˣ),
        h.cls = κ ∧
        (∀ y : (sectorNerve nd F) _⦋4⦌,
          (u ((sectorNerve nd F).δ 0 y) * u ((sectorNerve nd F).δ 2 y) *
            u ((sectorNerve nd F).δ 4 y)) /
          (u ((sectorNerve nd F).δ 1 y) * u ((sectorNerve nd F).δ 3 y)) =
            ω (((projection nd F).app (op ⦋4⦌) y).down)) ∧
        ∀ (y : LabelledSimplex nd F 3) z, u (y.scale z) = z * u y := Iff.rfl

end CatLib.PicardModule

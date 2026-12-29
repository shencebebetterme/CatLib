/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:00:45 +08:00
-/
module

public import CatLib.FusionCategory.Grading.PicardNerveInvariant

/-! # Sections of the Picard projection over the three-skeleton

The balanced reassociation determined by an associative square is
pulled through the four chosen changes of representative.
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

variable (nd : IsMugerNondegenerate C) {B : Type*} [Category* B] [MonoidalCategory B]
    (F : B ⥤ PicardModule k C) [@Functor.Monoidal _ _ _ _ _ (monoidal k C nd) F]
    {M N P L R X : B} (a : M ⊗ N ⟶ L) (b : L ⊗ P ⟶ X)
    (c : N ⊗ P ⟶ R) (d : M ⊗ R ⟶ X)
    (e : a ▷ P ≫ b = (α_ M N P).hom ≫ M ◁ c ≫ d)

include e in
/-- Every tetrahedron has a balanced lift, for the same edge
representatives and products on the entire nerve. -/
theorem exists_nerve_filler :
    Nonempty ((nerveProducts nd F).Filler a b c d) := by
  let := monoidal k C nd
  let U := μ F M N ≫ F.map a
  let V := μ F L P ≫ F.map b
  let W := μ F N P ≫ F.map c
  let Y := μ F M R ≫ F.map d
  obtain ⟨α,hα⟩ := imagePairing_cell nd F a b c d e
  exact ⟨_,(normalizedPairChange nd (F.obj M) (F.obj N) (F.obj L) U).pull_compatible
    (normalizedPairChange nd (F.obj L) (F.obj P) (F.obj X) V)
    (normalizedPairChange nd (F.obj N) (F.obj P) (F.obj R) W)
    (normalizedPairChange nd (F.obj M) (F.obj R) (F.obj X) Y)
    (normalizedPieceEquiv (F.obj X)).toEquivalence.fullyFaithfulFunctor α hα⟩

/-- One simultaneous choice on every tetrahedron. -/
def nerveSection : (nerveProducts nd F).Section where
  fill a b c d e := (exists_nerve_filler nd F a b c d e).some

end CatLib.PicardModule

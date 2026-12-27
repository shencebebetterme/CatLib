/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 05:25:40 +08:00
-/
import CatLib.FusionCategory.Sphericalization.CanonicalDimensions
import CatLib.TensorCategory.Pivotal.Hierarchy

/-! The canonical order-two action and equivalence, with the group in the field universe. -/

noncomputable section
universe u v w
open CategoryTheory MonoidalCategory CatLib CatLib.FusionCenter
open CatLib.SphericalCover CatLib.FusionCenter.CanonicalCover

attribute [local instance] CategoricalGroupAction.trivial
variable (k : Type u) [Field k] [IsAlgClosed k] (C : Type v) [Category.{w} C] [FusionCategory k C]

example : Cover k C ≌ EquivariantObject CoverGroup.{u} C := equivariantizationEquivalence k C
example :
    letI := CanonicalCover.monoidal (C := C) k
    letI := tensorAction k C
    (equivariantizationEquivalence k C).functor.Monoidal := equivariantizationMonoidal k C

example : Fintype.card CoverGroup.{u} = 2 := by decide

#print axioms SphericalCover.squareMonoidalAction
#print axioms SphericalCover.squareEquivalence
#print axioms CanonicalCover.equivariantizationMonoidal
#print axioms CanonicalCover.equivariantizationLinear
#print axioms CanonicalCover.equivariantizationForgetIso

-- ENO, Proposition 5.14. No characteristic-zero or nonzero-dimension assumption.
variable [NeZero (2 : k)]
attribute [local instance] CanonicalCover.fusion CanonicalCover.monoidal CanonicalCover.rigid

example : SphericalFusionCategory k (Cover k C) :=
  SphericalFusionCategory.ofSpherical k (pivotal k) (pivotal_isSpherical k)

example (A : Cover k C) : ((pivotal (C := C) k).iso.hom.app A).1 = A.lift.1.hom := rfl

example (A : Cover k C) : (pivotal (C := C) k).dim (Aᘁ : Cover k C) = (pivotal (C := C) k).dim A :=
  (pivotal_isSpherical k A).symm

example (X : C) [Simple X] :
    ∃ f g : X ≅ ((Xᘁ : C)ᘁ : C), g.hom = -f.hom ∧ f ≠ g ∧
      ∀ t : X ≅ ((Xᘁ : C)ᘁ : C),
        t.hom ≫ (t.homᘁ)ᘁ = (canonicalFourthDual k).hom.app X ↔ t = f ∨ t = g :=
  exists_two_lifts k C X

example : Nat.card (SimpleClass (Cover k C)) = 2 * Nat.card (SimpleClass C) :=
  rank_twice k C

example : TensorCategory.globalDim k (Cover k C) = 2 * TensorCategory.globalDim k C :=
  globalDim_twice k

#print axioms CanonicalCover.exists_two_lifts
#print axioms CanonicalCover.globalDim_twice

/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:16:49 +08:00
-/
module

public import CatLib.Classification.InvariantEquivalence
public import CatLib.FusionCategory.CondensationTransport
public import CatLib.FusionCategory.EtaleConjugate
public import CatLib.FusionCategory.Witt.Galois

/-! # Classification and condensation in Galois models

The right-module rank is invariant under conjugation of scalars as well as
linear braided equivalence. An algebra in a category presented by a Galois
model can be sent back to the original model with its multiplication intact.
-/

@[expose] public section
noncomputable section
namespace CatLib.Witt.Model
open CategoryTheory MonoidalCategory CondensableAlgebraClass
open scoped CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

variable {k : Type*} [Field k] {C : Type*} [Category* C]
    [FusionCategory k C] [BraidedCategory C] (X : Witt.Model k)
    (σ : k ≃+* k) (E : LinearBraidedEquivalence k C (X.conjugate σ).C)

/-- The same multiplication, read in the original category. -/
def imageAlgebra (A : C) [MonObj A] : Mon X.C := E.equiv.functor.mapMon.obj (Mon.mk A)

theorem image_etale {A : C} [MonObj A] (ha : IsConnectedEtaleAlgebraObject k A) :
    IsConnectedEtaleAlgebraObject k (X.imageAlgebra σ E A).X :=
  (conjugate_etale_iff (C := X.C) σ (X.imageAlgebra σ E A).X).mp
    (ha.map E.equiv.functor E.equiv.fullyFaithfulFunctor)

/-- Order isomorphism realizing algebra transport on all classes. -/
def imageClasses : CondensableAlgebraClass k C ≃o CondensableAlgebraClass k X.C :=
  E.condensableClasses.trans (CondensableAlgebraClass.conjugate (C := X.C) σ).symm

theorem imageClasses_of {A : C} [MonObj A] (ha : IsConnectedEtaleAlgebraObject k A) :
    X.imageClasses σ E (of ha) = of (X.image_etale σ E ha) :=
  (CondensableAlgebraClass.conjugate (C := X.C) σ).symm_apply_eq.mpr
    (CondensableAlgebraClass.conjugate_of σ (X.image_etale σ E ha)).symm

theorem image_rank (A : C) [MonObj A] :
    Nat.card (SimpleClass (RightModules (X.imageAlgebra σ E A).X)) =
      Nat.card (SimpleClass (RightModules A)) :=
  E.rightModuleRank A

theorem image_trivial_iff [IsAlgClosed k] {A : C} [MonObj A] (ha : IsConnectedEtaleAlgebraObject k A) :
    Nonempty (Mon.trivial X.C ≅ X.imageAlgebra σ E A) ↔ Nonempty (Mon.trivial C ≅ Mon.mk A) := by
  change Nonempty (Mon.trivial X.C ≅ Mon.mk (X.imageAlgebra σ E A).X) ↔ _
  rw [← bot_eq_of_iff (X.image_etale σ E ha), ← bot_eq_of_iff ha, ← X.imageClasses_of]
  have b : X.imageClasses σ E ⊥ = ⊥ := OrderIso.map_bot _
  rw [← b, (X.imageClasses σ E).injective.eq_iff]

include E in
theorem classifiedBy_rank {P : ℕ → Prop}
    (h : ClassifiedBy (isIsomorphicSetoid (condensableAlgebras k X.C).FullSubcategory)
      (fun A => Nat.card (SimpleClass (RightModules A.obj.X))) P) :
    ClassifiedBy (isIsomorphicSetoid (condensableAlgebras k C).FullSubcategory)
      (fun A => Nat.card (SimpleClass (RightModules A.obj.X))) P := by
  apply ClassifiedBy.ofEquiv ((X.imageClasses σ E).toEquiv.trans h.classesEquiv)
  intro A
  have ha : IsConnectedEtaleAlgebraObject k A.obj.X := A.property
  change (h.classesEquiv (X.imageClasses σ E (of ha))).val = _
  rw [X.imageClasses_of]
  exact E.rightModuleRank A.obj.X

/-- A comparison with a Witt model uses its own scalar action. -/
abbrev ComparisonFrom (Y : Witt.Model k) (D : Type*) [Category* D] [MonoidalCategory D]
    [BraidedCategory D] [Preadditive D] [Linear k D] := LinearBraidedEquivalence k D Y.C

/-- Linear braided equivalences between two chosen models. -/
abbrev Comparison (Y Z : Witt.Model k) := ComparisonFrom Z Y.C

def ComparisonFrom.changeModel {Y Z : Witt.Model k} {D : Type*} [Category* D] [MonoidalCategory D]
    [BraidedCategory D] [Preadditive D] [Linear k D] (F : ComparisonFrom Y D)
    (G : Comparison Z Y) : ComparisonFrom Z D :=
  F.trans G.symm

variable [IsAlgClosed k] [CharZero k]

/-- Conjugation commutes with condensation. Every local module and
every module map is unchanged by the comparison. -/
def condenseConjugateEquiv (B : X.C) [MonObj B] (hb : IsConnectedEtaleAlgebraObject k B) :
    Comparison ((X.condense B hb).conjugate σ)
      ((X.conjugate σ).condense B ((conjugate_etale_iff σ B).mpr hb)) := by
  letI := hb.1.1
  let modelLinear (Y : Witt.Model k) : Linear k Y.C := inferInstance
  let a := modelLinear ((X.condense B hb).conjugate σ)
  let b := modelLinear ((X.conjugate σ).condense B ((conjugate_etale_iff σ B).mpr hb))
  refine @LinearBraidedEquivalence.mk k _ (LocalModules B) (LocalModules B) _ _ _ _ _ _ _ a _ b
    CategoryTheory.Equivalence.refl (inferInstanceAs (𝟭 (LocalModules B)).Braided)
    (inferInstanceAs (𝟭 (LocalModules B)).Additive) ?_
  refine @CategoryTheory.Functor.Linear.mk k _ (LocalModules B) (LocalModules B) _ _ _ _ a b _ ?_
  intro U V f r
  apply ObjectProperty.hom_ext
  apply Monad.Algebra.Hom.ext
  rfl

/-- Identification of the image algebra before conjugation yields an
actual comparison of local module categories after conjugation. -/
def localEquiv {A : C} [MonObj A] (ha : IsConnectedEtaleAlgebraObject k A)
    {B : X.C} [MonObj B] (hb : IsConnectedEtaleAlgebraObject k B)
    (i : X.imageAlgebra σ E A ≅ Mon.mk B) :
    letI := ha.1.1
    ComparisonFrom ((X.condense B hb).conjugate σ) (LocalModules A) := by
  letI := ha.1.1
  letI := hb.1.1
  let F : ComparisonFrom ((X.conjugate σ).condense B ((conjugate_etale_iff σ B).mpr hb))
      (LocalModules A) :=
    E.condensationEquivalence (B := B) ha.1.2 i
  exact ComparisonFrom.changeModel F (X.condenseConjugateEquiv σ B hb)

end CatLib.Witt.Model

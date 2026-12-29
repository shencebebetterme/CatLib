/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:58:57 +08:00
-/
module

public import CatLib.FusionCategory.CondensableVacuum
public import CatLib.FusionCategory.Dimension.GaloisConjugate

/-! # Connected étale algebras under scalar conjugation

The change of scalar action fixes the monoidal category, the braiding
and its algebra maps. The dimension of the space of units is invariant,
so the same algebra classes have exactly the same embedding order.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] {C : Type*} [Category* C] [FusionCategory k C]
    (σ : k ≃+* k)

theorem conjugate_hom_finrank (X Y : C) :
    let n := Module.finrank k (X ⟶ Y)
    letI := FusionCategory.conjugate (C := C) σ
    Module.finrank k (X ⟶ Y) = n := by
  have u := (Linear.homCongr k (Iso.refl X) (ρ_ Y)).finrank_eq
  have e := (conjugate_fusionMultiplicity σ Y (𝟙_ C) X).trans u
  let := FusionCategory.conjugate (C := C) σ
  exact (Linear.homCongr k (Iso.refl X) (ρ_ Y)).finrank_eq.symm.trans e

variable [BraidedCategory C]

theorem conjugate_etale_iff (A : C) [MonObj A] :
    let p := IsConnectedEtaleAlgebraObject k A
    letI := FusionCategory.conjugate (C := C) σ
    IsConnectedEtaleAlgebraObject k A ↔ p := by
  have e := conjugate_hom_finrank σ (𝟙_ C) A
  exact ⟨fun h => ⟨h.1,e.symm.trans h.2⟩,fun h => ⟨h.1,e.trans h.2⟩⟩

/-- Equal object predicates induce the same thin skeleton. -/
def thinSkeletonCongr {T : Type*} [Category* T] {P Q : ObjectProperty T} (e : P = Q) :
    ThinSkeleton P.FullSubcategory ≃o ThinSkeleton Q.FullSubcategory := by
  subst Q
  exact OrderIso.refl _

theorem thinSkeletonCongr_mk {T : Type*} [Category* T] {P Q : ObjectProperty T} (e : P = Q)
    (A : T) (h : P A) (g : Q A) :
    thinSkeletonCongr e (ThinSkeleton.mk ⟨A,h⟩) = ThinSkeleton.mk ⟨A,g⟩ := by
  subst Q
  rfl

/-- An order isomorphism fixing all representatives and all algebra morphisms. -/
def CondensableAlgebraClass.conjugate :
    let T := CondensableAlgebraClass k C
    letI := FusionCategory.conjugate (C := C) σ
    T ≃o CondensableAlgebraClass k C :=
  thinSkeletonCongr (funext fun A => propext (conjugate_etale_iff σ A.X).symm)

theorem CondensableAlgebraClass.conjugate_of {A : C} [MonObj A]
    (h : IsConnectedEtaleAlgebraObject k A) :
    let x := conjugate (C := C) σ (of h)
    let g := (conjugate_etale_iff σ A).mpr h
    letI := FusionCategory.conjugate (C := C) σ
    x = of g := by
  dsimp only [conjugate,of]
  exact thinSkeletonCongr_mk ..

theorem IsCompletelyAnisotropic.conjugate (h : IsCompletelyAnisotropic k C) :
    letI := FusionCategory.conjugate (C := C) σ
    IsCompletelyAnisotropic k C := by
  have hs := (CondensableAlgebraClass.conjugate (C := C) σ).toEquiv.subsingleton_congr.mp
    (completelyAnisotropic_iff_subsingleton.mp h)
  let := FusionCategory.conjugate (C := C) σ
  exact completelyAnisotropic_iff_subsingleton.mpr hs

/-- The identity is a braided comparison whenever it intertwines the
two scalar actions. Its action on objects and morphisms is definitional. -/
def LinearBraidedEquivalence.identityOfLinear {D : Type*} [Category* D] [MonoidalCategory D]
    [BraidedCategory D] [Preadditive D] (a b : Linear k D)
    (lin : @Functor.Linear k _ D D _ _ _ _ a b (𝟭 D)) :
    @LinearBraidedEquivalence k _ D D _ _ _ _ _ _ _ a _ b :=
  @LinearBraidedEquivalence.mk k _ D D _ _ _ _ _ _ _ a _ b
    CategoryTheory.Equivalence.refl (inferInstanceAs (𝟭 D).Braided)
    (inferInstanceAs (𝟭 D).Additive) lin

/-- Conjugating the scalar action before or after forming local modules
gives a linear braided equivalence fixing each module and each map. -/
def IsConnectedEtaleAlgebraObject.localConjugateEquiv [IsAlgClosed k] {A : C} [MonObj A]
    (ha : IsConnectedEtaleAlgebraObject k A) :
    letI := ha.1.1
    letI := LocalModules.braidedFusion k A ha
    let a := conjugateLinear (C := LocalModules A) σ
    let h := (conjugate_etale_iff σ A).mpr ha
    letI := FusionCategory.conjugate (C := C) σ
    letI := LocalModules.braidedFusion k A h
    @LinearBraidedEquivalence k _ (LocalModules A) (LocalModules A) _ _ _ _ _ _ _ a _
      (inferInstanceAs (Linear k (LocalModules A))) := by
  letI := ha.1.1
  letI := LocalModules.braidedFusion k A ha
  let a := conjugateLinear (C := LocalModules A) σ
  let h := (conjugate_etale_iff σ A).mpr ha
  letI := FusionCategory.conjugate (C := C) σ
  letI := LocalModules.braidedFusion k A h
  let b : Linear k (LocalModules A) := inferInstance
  exact LinearBraidedEquivalence.identityOfLinear a b
    ⟨fun _ _ => ObjectProperty.hom_ext _ (Monad.Algebra.Hom.ext rfl)⟩

end CatLib

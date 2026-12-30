/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:56:11 +08:00
-/
module

public import CatLib.FusionCategory.EtaleAdjoint
public import CatLib.FusionCategory.EtaleKernel
public import CatLib.FusionCategory.Dimension.Dominant
public import CatLib.TensorCategory.ExactSequence.FiniteKernel

/-! # Recognizing completely anisotropic quotients

A dominant braided tensor functor has completely anisotropic target
if and only if all connected étale algebras in the source belong to
its kernel. The reverse implication uses characteristic zero to pull
étale algebras back along a right adjoint. Dominance gives the epimorphic
counit that recovers each target algebra as a quotient.
-/

@[expose] public section
namespace CatLib
open CategoryTheory MonoidalCategory Limits
open scoped CategoryTheory.Obj
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000

/-- The counit in a semisimple target splits, so any functor can test
triviality on the counit cover. The testing functor need not be additive. -/
theorem IsDominant.isSumOfTensorUnits_of_counit (k : Type*) [Field k]
    {C D B : Type*} [Category* C] [Category* D] [Category* B]
    [FusionCategory k D] [TensorCategory k B]
    {F : C ⥤ D} {R : D ⥤ C} (dom : IsDominant F) (a : F ⊣ R)
    (T : D ⥤ B) (A : D) (u : IsSumOfTensorUnits (T.obj (F.obj (R.obj A)))) :
    IsSumOfTensorUnits (T.obj A) := by
  let := FusionCategory.projective k A
  let := injective_of_projective A
  have := dom.epi_counit a A
  have : IsSplitEpi (a.counit.app A) := IsSplitEpi.mk'
    ⟨Projective.factorThru (𝟙 A) _, Projective.factorThru_comp _ _⟩
  exact u.quotient k (T.map (a.counit.app A))

variable {k : Type*} [Field k] {C D : Type*} [Category* C] [Category* D]
    [FusionCategory k C] [BraidedCategory C] [FusionCategory k D] [BraidedCategory D]

/-- Connectedness makes the unit invertible when the carrier is a sum of units. -/
theorem IsConnectedEtaleAlgebraObject.trivial_of_isSumOfTensorUnits {A : D} [MonObj A]
    (a : IsConnectedEtaleAlgebraObject k A) (u : IsSumOfTensorUnits A) :
    Nonempty (Mon.trivial D ≅ Mon.mk A) := by
  let j : Mon.trivial D ⟶ Mon.mk A := default
  let f : 𝟙_ D ⟶ A := j.hom
  have : IsMonHom f := j.isMonHom_hom
  have := (CondensableAlgebraClass.vacuum k D).splitMono f a.not_isZero
  let : Simple (𝟙_ D) := FusionCategory.simpleUnit k
  have nz : f ≠ 0 := fun z => id_nonzero (𝟙_ D) ((cancel_mono f).mp (by simp [z]))
  have : Epi f := ⟨by
    intro Y g p hp
    apply u.ext
    intro b
    obtain ⟨c,rfl⟩ := (finrank_eq_one_iff_of_nonzero' _ nz).mp a.2 b
    rw [Linear.smul_comp, Linear.smul_comp, hp]⟩
  have := isIso_of_mono_of_epi f
  exact ⟨Mon.mkIso' (asIso f)⟩

variable [IsAlgClosed k] [CharZero k] {F : C ⥤ D} [F.Braided] [F.Additive] [F.Linear k]

/-- A dominant braided tensor functor detects complete anisotropy of its
target by testing connected étale algebras in the source alone. -/
theorem IsDominant.completelyAnisotropic_iff (dom : IsDominant F) :
    IsCompletelyAnisotropic k D ↔
      ∀ (A : C) [MonObj A], IsConnectedEtaleAlgebraObject k A → tensorKernel F A := by
  refine ⟨fun h _ _ a => h.etale_kernel F a.1, ?_⟩
  intro h A m a
  let := SimpleClass.fintype k C
  obtain ⟨R,⟨adj⟩⟩ := SemisimpleAdjoint.exists_rightAdjoint k F
  let := adj.rightAdjointLaxMonoidal
  have t : IsSumOfTensorUnits (F.obj (R.obj A)) :=
    h (R.mapMon.obj (Mon.mk A)).X (a.rightAdjoint adj)
  exact a.trivial_of_isSumOfTensorUnits (dom.isSumOfTensorUnits_of_counit k adj (𝟭 D) A t)

/-- For an exact sequence it suffices to test membership in the first
functor's essential image. -/
theorem TensorExactSequence.completelyAnisotropic_quotient_iff
    {B : Type*} [Category* B] {i : B ⥤ C} (s : TensorExactSequence i F) :
    IsCompletelyAnisotropic k D ↔
      ∀ (A : C) [MonObj A], IsConnectedEtaleAlgebraObject k A → i.essImage A := by
  simp only [s.kernel, s.dominant.dominant.completelyAnisotropic_iff (k := k)]

/-- Equivalently, descent of connected étale algebras along the kernel
is an equivalence of categories precisely for an anisotropic quotient. -/
theorem TensorExactSequence.etale_equivalence_iff
    {B : Type*} [Category* B] [FusionCategory k B] [BraidedCategory B]
    {i : B ⥤ C} [i.Braided] [i.Additive] [i.Linear k] (s : TensorExactSequence i F)
    (ff : i.FullyFaithful) :
    (CondensableAlgebraClass.mapFunctor (k := k) i ff).IsEquivalence ↔
      IsCompletelyAnisotropic k D :=
  (CondensableAlgebraClass.mapFunctor_isEquivalence_iff i ff).trans
    s.completelyAnisotropic_quotient_iff.symm

end CatLib

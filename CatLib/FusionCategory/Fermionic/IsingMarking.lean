/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:41:36 +08:00
-/
module

public import CatLib.FusionCategory.Grading.TambaraYamagamiClassification
public import CatLib.FusionCategory.Witt.FermionEmbedding
public import CatLib.FusionCategory.SuperWitt.MinimalExtension
public import CatLib.FusionCategory.Witt.WeakGeneration
public import CatLib.Models.GradedVec.Scalar.SVecBridge

/-!
# The Ising fermion as a marking

A nonpointed nondegenerate braided fusion category of dimension four
contains a copy of super vector spaces. Its Witt class maps to zero
under superization.

The statement follows quantum-topology 4934c65, R0765, copyright 2026 Anthropic PBC,
Apache-2.0.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory TensorCategory
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 180000

namespace FusionGrading
variable (k : Type) [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type*} [Category.{0} C] [FusionCategory k C]

/-- Every noninvertible simple in dimension four has squared dimension two. -/
theorem spin_sq_of_four (dim : fusionGlobalFPDim (C := C) k = 4)
    (X : C) [Simple X] (nx : ¬ IsTensorInvertible X) : fusionFPDim k X ^ 2 = 2 := by
  have alt := simple_sq_of_prime_square_of_charZero k Nat.prime_two
    (C := C) (by norm_num; exact dim) (SimpleClass.of X)
  rw [fusionFPDim_iso k (SimpleClass.repOfIso X)] at alt
  exact_mod_cast alt.resolve_left (mt (simple_invertible_iff_fpDim_sq_one k X).mpr nx)

theorem generalized_of_four_nonpointed (d : fusionGlobalFPDim (C := C) k = 4)
    (np : ¬ IsPointedTensorCategory (C := C)) : HasGeneralizedTambaraYamagamiRules C :=
  generalizedTambaraYamagami_of_fpDim_sq_two k np (fun X _ h => spin_sq_of_four k d X h)

end FusionGrading

namespace Witt.Model
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {X : Witt.Model k}

/-- The nontrivial neutral label of a generalized Tambara–Yamagami
model determines a braided embedding of super vector spaces. -/
theorem embedding_of_generalized (h : HasGeneralizedTambaraYamagamiRules X.C) :
    Nonempty (LinearBraidedEmbedding k (SVec k) X.C) := by
  let := SimpleClass.fintype k X.C
  obtain ⟨f,hf,pair⟩ := h.exists_neutral_fermion_over k X.nd
  let S := (fusionUniversalGrading k X.C).neutralClasses
  have mem (i : SimpleClass X.C) : S.mem i ↔ i = fusionUnitClass k ∨ i = f := pair i
  have nf : f ≠ fusionUnitClass k := by
    obtain ⟨g,ng,_,p⟩ := h.neutral_pair k X.nd
    exact fun e => ng ((((pair g).mp ((p g).mpr (Or.inr rfl))).resolve_left ng).trans e)
  let := AdmitsFusion.ofExisting k S.Category
  let F := S.property.ι
  let ff := S.property.fullyFaithfulι
  let a : S.Category := ⟨f.rep,(S.simple_rep f).mpr ((mem f).mpr (Or.inr rfl))⟩
  have ne : IsEmpty (a ≅ 𝟙_ S.Category) :=
    ⟨fun e => nf (SimpleClass.eq_of_iso (F.mapIso e ≪≫ (fusionUnitClassRepIso k).symm))⟩
  have sq : Nonempty (a ⊗ a ≅ 𝟙_ S.Category) := ⟨ff.preimageIso hf.square.some⟩
  let := FusionCategory.simpleUnit (C := S.Category) k
  have sa : Simple a := (show IsTensorInvertible a from ⟨a,sq,sq⟩).simple
  have cross : (β_ a a).hom = (-1 : k) • 𝟙 (a ⊗ a) := by
    rw [neg_one_smul]
    apply ff.map_injective
    rw [Functor.map_neg, CategoryTheory.Functor.map_id]
    exact hf.crossing
  have cover (Y : S.Category) (s : Simple Y) :
      Nonempty (Y ≅ 𝟙_ S.Category) ∨ Nonempty (Y ≅ a) := by
    let i := SimpleClass.of Y
    let j := S.simpleEquiv i
    let e : F.obj Y ≅ j.val.rep :=
      F.mapIso (SimpleClass.repOfIso Y).symm ≪≫ (S.underlyingRepIso i).symm
    rcases (mem j.val).mp j.property with p|p
    · exact Or.inl ⟨ff.preimageIso (e ≪≫ eqToIso (congrArg SimpleClass.rep p) ≪≫
        fusionUnitClassRepIso k)⟩
    · exact Or.inr ⟨ff.preimageIso (e ≪≫ eqToIso (congrArg SimpleClass.rep p))⟩
  obtain ⟨G,_,add,lin,full,faith,_⟩ :=
    exists_superVec_embedding k sa ne sq cross (fun Y s _ => cover Y s)
  let E := (VecG.sVecEquivalence k).symm
  exact ⟨{ F := E.equiv.functor ⋙ G ⋙ F
           ff := E.equiv.fullyFaithfulFunctor.comp
             ((Functor.FullyFaithful.ofFullyFaithful G).comp ff) }⟩

/-- Any Ising model has a distinguished marking making it a minimal extension. -/
theorem ising_marking (d : fusionGlobalFPDim (C := X.C) k = 4)
    (np : ¬ IsPointedTensorCategory (C := X.C)) :
    ∃ j : LinearBraidedEmbedding k (SVec k) X.C,
      SuperWitt.IsMinimalExtension (SuperWitt.sVec k) X j := by
  obtain ⟨j⟩ := X.embedding_of_generalized (FusionGrading.generalized_of_four_nonpointed k d np)
  refine ⟨j,(SuperWitt.isMinimalExtension_iff (B := SuperWitt.sVec k) (U := X) j).mpr ?_⟩
  change 2 * fusionGlobalFPDim (C := SVec k) k = _
  rw [SVec.globalFPDim, d]
  norm_num

/-- Superization of any Ising class is zero. -/
theorem baseChange_ising (d : fusionGlobalFPDim (C := X.C) k = 4)
    (np : ¬ IsPointedTensorCategory (C := X.C)) :
    SuperWitt.baseChange k (Witt.classOf X) = 0 := by
  obtain ⟨j,hj⟩ := X.ising_marking d np
  exact SuperWitt.baseChange_eq_zero_of_minimalExtension j hj

end Witt.Model

namespace Witt

/-- The entire Ising subgroup is killed by superization. -/
theorem isingSubgroup_le_ker (k : Type) [Field k] [IsAlgClosed k] [CharZero k] :
    isingSubgroup k ≤ (SuperWitt.baseChange k).ker := by
  rw [isingSubgroup, AddSubgroup.closure_le]
  rintro _ ⟨X,d,np,rfl⟩
  exact X.baseChange_ising d np

end Witt
end CatLib

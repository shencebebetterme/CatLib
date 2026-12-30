/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:36:30 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.WeakIntegralityIndex
public import CatLib.FusionCategory.GoodReduction.Dimension
public import CatLib.FusionCategory.Grothendieck.ModelScalarAction
public import CatLib.FusionCategory.Sphericalization.PerronConjugate
public import CatLib.FusionCategory.Unitarity.Conjugate
public import CatLib.FusionCategory.Unitarity.Embedding
public import CatLib.NumberTheory.CodegreeNorm
public import CatLib.NumberTheory.FixedField
public import Mathlib.Analysis.Complex.Basic
import CatLib.FusionCategory.TensorFunctor

/-!
# Unitarity in a Galois orbit

Unitarizability and pseudo-unitarity define tensor-invariant properties.
The existence of a scalar conjugate with either property is independent
of the starting category in the orbit. Unitarizability itself is invariant
under continuous automorphisms of the complex numbers.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory TensorCategory GradedHilbert FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000

variable {C D : Type*} [Category* C] [Category* D] [FusionCategory ℂ C] [FusionCategory ℂ D]

/-- A complex-linear structure in the Galois orbit has intrinsic
dimension equal to its global Frobenius–Perron dimension. -/
def HasPseudoUnitaryConjugate (D : Type*) [Category* D] [FusionCategory ℂ D] : Prop :=
  ∃ σ : ℂ ≃ₐ[ℚ] ℂ,
    letI := FusionCategory.conjugate (C := D) σ.toRingEquiv
    IsPseudoUnitary D

/-- Some conjugate admits a tensor equivalence with a graded Hilbert model. -/
def HasUnitaryConjugate (D : Type*) [Category* D] [FusionCategory ℂ D] : Prop :=
  ∃ σ : ℂ ≃ₐ[ℚ] ℂ,
    letI := FusionCategory.conjugate (C := D) σ.toRingEquiv
    Nonempty (UnitaryModel D)

/-- The numerical pseudo-unitarity criterion without a choice of pivotal structure. -/
theorem pseudoUnitary_conjugate_iff_globalDim (σ : ℂ ≃ₐ[ℚ] ℂ) :
    (letI := FusionCategory.conjugate (C := C) σ.toRingEquiv
     IsPseudoUnitary C) ↔ σ (globalDim ℂ C) = (fusionGlobalFPDim (C := C) ℂ : ℂ) := by
  let := SimpleClass.fintype ℂ C
  rw [FusionCategory.intrinsicDim_eq ℂ C (FusionCenter.simpleDoubleDualIso ℂ)]
  exact pseudoUnitary_conjugate_iff_dimension σ (FusionCenter.simpleDoubleDualIso ℂ)

/-- A single automorphism must simultaneously carry all intrinsic squared
norms to the squared Perron dimensions. Equality of the global dimensions
forces these equalities on every simple, with any double-dual identifications. -/
theorem pseudoUnitary_conjugate_iff_squaredNorm (σ : ℂ ≃ₐ[ℚ] ℂ) :
    (letI := FusionCategory.conjugate (C := C) σ.toRingEquiv
     IsPseudoUnitary C) ↔
      ∀ (X : C) [Simple X] (e : X ≅ (doubleDual C).obj X),
        σ (squaredNormOfIso ℂ e) = (fusionFPDim ℂ X : ℂ) ^ 2 := by
  constructor
  · intro p X s e
    have moved := conjugate_squaredNormOfIso σ.toRingEquiv e
    let := FusionCategory.conjugate (C := C) σ.toRingEquiv
    exact moved.symm.trans (squaredNorm_eq_fpDim_sq p e)
  · intro h
    rw [pseudoUnitary_conjugate_iff_globalDim]
    let := SimpleClass.fintype ℂ C
    rw [FusionCategory.intrinsicDim_eq ℂ C (simpleDoubleDualIso ℂ)]
    unfold categoricalDimOfIso
    rw [map_sum, fusionGlobalFPDim_eq_sum, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun i _ => (h i.rep _).trans (Complex.ofReal_pow _ _).symm

theorem hasPseudoUnitaryConjugate_iff :
    HasPseudoUnitaryConjugate C ↔ ∃ σ : ℂ ≃ₐ[ℚ] ℂ,
      σ (globalDim ℂ C) = (fusionGlobalFPDim (C := C) ℂ : ℂ) :=
  exists_congr fun σ => pseudoUnitary_conjugate_iff_globalDim σ

/-- A single scalar automorphism makes an entire finite family pseudo-unitary
exactly when it takes the sum of the intrinsic dimensions to the sum of the
Perron dimensions. Every summand has its own Perron upper bound. -/
theorem FusionModel.simultaneous_pseudoUnitary_iff_sum {ι : Type*} [Fintype ι]
    (P : ι → FusionModel ℂ) (σ : ℂ ≃ₐ[ℚ] ℂ) :
    (∀ i, IsPseudoUnitary ((P i).conjugate σ.toRingEquiv).carrier) ↔
      σ (∑ i, globalDim ℂ (P i).carrier) =
        ∑ i, (fusionGlobalFPDim (C := (P i).carrier) ℂ : ℂ) := by
  rw [map_sum]
  constructor
  · intro p
    exact Finset.sum_congr rfl fun i _ =>
      (pseudoUnitary_conjugate_iff_globalDim (C := (P i).carrier) σ).mp (p i)
  · intro h i
    let d (j : ι) := σ (globalDim ℂ (P j).carrier)
    have b (j : ι) : ((d j).re : ℂ) = d j ∧ 0 < (d j).re ∧
        (d j).re ≤ fusionGlobalFPDim (C := (P j).carrier) ℂ := by
      let := SimpleClass.fintype ℂ (P j).carrier
      unfold d
      rw [FusionCategory.intrinsicDim_eq ℂ (P j).carrier (simpleDoubleDualIso ℂ)]
      exact IntrinsicSphericalization.conjugate_intrinsicDimension_bounds _ σ
    have eq : ∑ j, (d j).re = ∑ j, fusionGlobalFPDim (C := (P j).carrier) ℂ := by
      simpa only [d, Complex.re_sum, Complex.ofReal_re] using congrArg Complex.re h
    have ei := (Finset.sum_eq_sum_iff_of_le (fun j _ => (b j).2.2)).mp eq i (Finset.mem_univ i)
    exact (pseudoUnitary_conjugate_iff_globalDim (C := (P i).carrier) σ).mpr
      ((b i).1.symm.trans (congrArg Complex.ofReal ei))

/-- One minimal-polynomial equality tests the existence of a common
pseudo-unitary conjugating automorphism for a finite family. -/
theorem FusionModel.simultaneous_pseudoUnitary_iff_minpoly {ι : Type*} [Fintype ι]
    (P : ι → FusionModel ℂ) :
    (∃ σ : ℂ ≃ₐ[ℚ] ℂ, ∀ i, IsPseudoUnitary ((P i).conjugate σ.toRingEquiv).carrier) ↔
      minpoly ℤ (∑ i, globalDim ℂ (P i).carrier) =
        minpoly ℤ (∑ i, (fusionGlobalFPDim (C := (P i).carrier) ℂ : ℂ)) := by
  rw [exists_congr (FusionModel.simultaneous_pseudoUnitary_iff_sum P)]
  constructor
  · rintro ⟨σ,h⟩
    rw [← h]
    exact (minpoly.algHom_eq (σ.toAlgHom.restrictScalars ℤ) σ.injective _).symm
  · intro h
    have p : IsIntegral ℤ (∑ i, (fusionGlobalFPDim (C := (P i).carrier) ℂ : ℂ)) :=
      IsIntegral.sum _ fun i _ =>
        (isIntegral_algebraMap_iff (R := ℤ) (A := ℝ)).mpr (fusionGlobalFPDim_isIntegral ℂ)
    obtain ⟨σ,e⟩ := exists_complex_lift_of_minpoly_root
      (w := ∑ i, globalDim ℂ (P i).carrier) p (by rw [← h, minpoly.aeval])
    exact ⟨σ.symm, (congrArg σ.symm e.symm).trans (σ.symm_apply_apply _)⟩

/-- An arithmetic test for a pseudo-unitary member of the Galois orbit.
Only the two dimensions are needed, with no rank, pivotal or braiding data. -/
theorem hasPseudoUnitaryConjugate_iff_minpoly :
    HasPseudoUnitaryConjugate C ↔
      minpoly ℤ (globalDim ℂ C) = minpoly ℤ (fusionGlobalFPDim (C := C) ℂ : ℂ) := by
  simpa only [Fintype.sum_unique, forall_const, HasPseudoUnitaryConjugate, FusionModel.conjugate] using
    FusionModel.simultaneous_pseudoUnitary_iff_minpoly (fun _ : Unit => (⟨C⟩ : FusionModel ℂ))

theorem IsPseudoUnitary.hasPseudoUnitaryConjugate (p : IsPseudoUnitary C) :
    HasPseudoUnitaryConjugate C :=
  hasPseudoUnitaryConjugate_iff.mpr ⟨1,(isPseudoUnitary_iff_globalDim C).mp p⟩

theorem HasPseudoUnitaryConjugate.of_weak (h : IsWeaklyIntegralFusion (C := C) ℂ) :
    HasPseudoUnitaryConjugate C := by
  let := SimpleClass.fintype ℂ C
  exact (IntrinsicSphericalization.pseudoUnitary_of_weaklyIntegral h).hasPseudoUnitaryConjugate

theorem HasUnitaryConjugate.pseudoUnitary (h : HasUnitaryConjugate C) :
    HasPseudoUnitaryConjugate C := by
  obtain ⟨σ,u⟩ := h
  refine ⟨σ,?_⟩
  let := FusionCategory.conjugate (C := C) σ.toRingEquiv
  exact u.some.pseudoUnitary

theorem TensorCategory.IsTensorEquivalent.hasUnitaryConjugate_iff
    (e : IsTensorEquivalent ℂ C D) : HasUnitaryConjugate C ↔ HasUnitaryConjugate D := by
  apply exists_congr
  intro σ
  have E := e.conjugateScalars σ.toRingEquiv
  let := FusionCategory.conjugate (C := C) σ.toRingEquiv
  let := FusionCategory.conjugate (C := D) σ.toRingEquiv
  exact E.unitaryModel_iff

theorem TensorCategory.IsTensorEquivalent.hasPseudoUnitaryConjugate_iff
    (e : IsTensorEquivalent ℂ C D) :
    HasPseudoUnitaryConjugate C ↔ HasPseudoUnitaryConjugate D := by
  apply exists_congr
  intro σ
  have E := e.conjugateScalars σ.toRingEquiv
  let := FusionCategory.conjugate (C := C) σ.toRingEquiv
  let := FusionCategory.conjugate (C := D) σ.toRingEquiv
  exact E.pseudoUnitary_iff

theorem HasUnitaryConjugate.conjugate_iff (σ : ℂ ≃ₐ[ℚ] ℂ) :
    (letI := FusionCategory.conjugate (C := C) σ.toRingEquiv
     HasUnitaryConjugate C) ↔ HasUnitaryConjugate C :=
  (⟨C⟩ : FusionModel ℂ).exists_conjugate_conjugate_iff
    (fun P => Nonempty (UnitaryModel P.carrier)) (fun e => e.unitaryModel_iff) σ

theorem HasPseudoUnitaryConjugate.conjugate_iff (σ : ℂ ≃ₐ[ℚ] ℂ) :
    (letI := FusionCategory.conjugate (C := C) σ.toRingEquiv
     HasPseudoUnitaryConjugate C) ↔ HasPseudoUnitaryConjugate C :=
  (⟨C⟩ : FusionModel ℂ).exists_conjugate_conjugate_iff
    (fun P => IsPseudoUnitary P.carrier) (fun e => e.pseudoUnitary_iff) σ

/-- The ordinary conjugate Hilbert category presents the scalar twist
by complex conjugation, with no hypothesis on rank. -/
theorem GradedHilbert.UnitaryModel.conjugate (U : UnitaryModel C) :
    letI := FusionCategory.conjugate (C := C) (starRingAut (R := ℂ))
    Nonempty (UnitaryModel C) := by
  let P : FusionModel ℂ := ⟨C⟩
  exact UnitaryModel.of_tensor_equivalence (E := CatLib.Unitary.Conjugate U.Category)
    (C := (P.conjugate (starRingAut (R := ℂ))).carrier)
    (U.tensorEquivalent.conjugateScalars (starRingAut (R := ℂ)))

/-- Continuous automorphisms preserve and reflect unitarizability. -/
theorem unitaryModel_conjugate_iff_of_continuous (σ : ℂ ≃+* ℂ) (hc : Continuous σ) :
    (letI := FusionCategory.conjugate (C := C) σ
     Nonempty (UnitaryModel C)) ↔ Nonempty (UnitaryModel C) := by
  let P : FusionModel ℂ := ⟨C⟩
  change Nonempty (UnitaryModel (P.conjugate σ).carrier) ↔ Nonempty (UnitaryModel P.carrier)
  rcases Complex.ringHom_eq_id_or_conj_of_continuous (f := σ.toRingHom) hc with id|conj
  · have eq : σ = RingEquiv.refl ℂ := by
      exact RingEquiv.ext fun z => congrArg (fun f : ℂ →+* ℂ => f z) id
    rw [eq]
    exact P.conjugate_refl.unitaryModel_iff
  · have eq : σ = starRingAut (R := ℂ) := by
      exact RingEquiv.ext fun z => congrArg (fun f : ℂ →+* ℂ => f z) conj
    rw [eq]
    refine ⟨fun h => ?_, fun h => h.some.conjugate⟩
    exact (P.conjugate_symm (starRingAut (R := ℂ))).unitaryModel h.some.conjugate

theorem GradedHilbert.UnitaryModel.hasUnitaryConjugate (U : UnitaryModel C) :
    HasUnitaryConjugate C :=
  ⟨1, (⟨C⟩ : FusionModel ℂ).conjugate_refl.symm.unitaryModel ⟨U⟩⟩

open IntermediateField
open scoped IntermediateField

/-- In an orbit with a pseudo-unitary member, an automorphism fixes the
intrinsic global dimension exactly when it fixes all intrinsic squared norms. -/
theorem HasPseudoUnitaryConjugate.fix_globalDim_iff (h : HasPseudoUnitaryConjugate C)
    (τ : ℂ ≃ₐ[ℚ] ℂ) :
    τ (globalDim ℂ C) = globalDim ℂ C ↔
      ∀ (X : C) [Simple X] (e : X ≅ (doubleDual C).obj X),
        τ (squaredNormOfIso ℂ e) = squaredNormOfIso ℂ e := by
  constructor
  · obtain ⟨σ,p⟩ := h
    intro fixed X s e
    have dim := (pseudoUnitary_conjugate_iff_globalDim (C := C) σ).mp p
    have moved := (pseudoUnitary_conjugate_iff_globalDim (C := C) (τ.trans σ)).mpr
      ((congrArg σ fixed).trans dim)
    apply σ.injective
    exact ((pseudoUnitary_conjugate_iff_squaredNorm (C := C) (τ.trans σ)).mp moved X e).trans
      ((pseudoUnitary_conjugate_iff_squaredNorm (C := C) σ).mp p X e).symm
  · intro fixed
    let := SimpleClass.fintype ℂ C
    rw [FusionCategory.intrinsicDim_eq ℂ C (simpleDoubleDualIso ℂ)]
    unfold categoricalDimOfIso
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => fixed i.rep _

/-- The intrinsic dimension field contains each squared norm, including
for a category whose pseudo-unitary structure exists only after twisting. -/
theorem HasPseudoUnitaryConjugate.squaredNorm_mem (h : HasPseudoUnitaryConjugate C)
    {X : C} [Simple X] (e : X ≅ (doubleDual C).obj X) :
    squaredNormOfIso ℂ e ∈ ℚ⟮globalDim ℂ C⟯ := by
  have D : IsIntegral ℤ (globalDim ℂ C) := by
    let := SimpleClass.fintype ℂ C
    rw [FusionCategory.intrinsicDim_eq ℂ C (simpleDoubleDualIso ℂ)]
    exact IntrinsicSphericalization.intrinsicDimension_isIntegral _
  have n : IsIntegral ℤ (squaredNormOfIso ℂ e) := by
    let s := simpleDoubleDualIso (C := C) ℂ
    rw [← squaredNormOfIso_congr ℂ (SimpleClass.repOfIso X) (s _) e]
    exact (squaredNormOfIso_totallyPositive ℂ s _).2
  apply mem_of_fixed_complex _ (adjoin_simple_le_iff.mpr (mem_algebraicClosure_iff'.mpr D.tower_top))
    (mem_algebraicClosure_iff'.mpr n.tower_top)
  intro τ fixed
  exact (h.fix_globalDim_iff τ.toRatAlgEquiv).mp (fixed _ (mem_adjoin_simple_self ℚ _)) X e

/-- In the presence of a pseudo-unitary conjugate, the global dimension
and the full collection of squared norms generate the same number field. -/
theorem HasPseudoUnitaryConjugate.adjoin_squaredNorm (h : HasPseudoUnitaryConjugate C)
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep) :
    adjoin ℚ (Set.range (fun i => squaredNormOfIso ℂ (s i))) = ℚ⟮globalDim ℂ C⟯ := by
  apply le_antisymm
  · apply adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    exact h.squaredNorm_mem (s i)
  · apply adjoin_simple_le_iff.mpr
    let := SimpleClass.fintype ℂ C
    rw [FusionCategory.intrinsicDim_eq ℂ C s]
    unfold categoricalDimOfIso
    exact sum_mem fun i _ => subset_adjoin ℚ _ (Set.mem_range_self i)

section Full
variable (F : C ⥤ D) [F.Additive] [F.Monoidal] [F.Linear ℂ] [F.Full]

include F

/-- Every full linear tensor functor into a category with a unitary model
induces a unitary model of its source. -/
theorem GradedHilbert.UnitaryModel.of_full (h : Nonempty (UnitaryModel D)) :
    Nonempty (UnitaryModel C) := by
  let := (isTensorFunctor_of_fusion ℂ F).toFaithful
  exact of_embedding F (Functor.FullyFaithful.ofFullyFaithful F) h

/-- The very same scalar twist gives a unitary model of the source. -/
theorem HasUnitaryConjugate.of_full (h : HasUnitaryConjugate D) :
    HasUnitaryConjugate C := by
  obtain ⟨σ,p⟩ := h
  refine ⟨σ,?_⟩
  have linear := conjugate_linear σ.toRingEquiv F
  let := FusionCategory.conjugate (C := C) σ.toRingEquiv
  let := FusionCategory.conjugate (C := D) σ.toRingEquiv
  exact UnitaryModel.of_full F p

/-- A full linear tensor functor realizes each intrinsic squared norm of the
source by a simple object of the target, preserving its Perron dimension. -/
private theorem norm_image (X : C) [Simple X] (s : X ≅ (doubleDual C).obj X) :
    ∃ (_ : Simple (F.obj X)) (t : F.obj X ≅ (doubleDual D).obj (F.obj X)),
      squaredNormOfIso ℂ t = squaredNormOfIso ℂ s ∧
        fusionFPDim ℂ (F.obj X) = fusionFPDim ℂ X := by
  let := isTensorFunctor_of_fusion ℂ F
  let := IsTensorFunctor.simple_obj_of_full ℂ F X
  let := AdmitsMultifusion.ofExisting ℂ D
  let t : F.obj X ≅ (doubleDual D).obj (F.obj X) :=
    (nonempty_iso_rightDual_rightDual ℂ (F.obj X)).some
  exact ⟨inferInstance, t, squaredNormOfIso_map ℂ F s t,
    fusionFPDim_map ℂ F (fun X Y => (Functor.Monoidal.μIso F X Y).symm)
      (Functor.Monoidal.εIso F).symm X⟩

/-- A full linear tensor functor preserves the choice of automorphism
witnessing pseudo-unitarity of the target after scalar conjugation. -/
theorem pseudoUnitary_conjugate_of_full (σ : ℂ ≃ₐ[ℚ] ℂ)
    (p : letI := FusionCategory.conjugate (C := D) σ.toRingEquiv
         IsPseudoUnitary D) :
    letI := FusionCategory.conjugate (C := C) σ.toRingEquiv
    IsPseudoUnitary C := by
  rw [pseudoUnitary_conjugate_iff_squaredNorm] at p ⊢
  intro X _ e
  obtain ⟨s,t,n,d⟩ := norm_image F X e
  rw [← n,p _ t,d]

/-- Pseudo-unitarity descends along any full linear tensor functor. -/
theorem IsPseudoUnitary.of_full (p : IsPseudoUnitary D) : IsPseudoUnitary C := by
  rw [isPseudoUnitary_iff_globalDim] at p ⊢
  exact (pseudoUnitary_conjugate_iff_globalDim (C := C) 1).mp
    (pseudoUnitary_conjugate_of_full F 1 ((pseudoUnitary_conjugate_iff_globalDim (C := D) 1).mpr p))

theorem HasPseudoUnitaryConjugate.of_full (h : HasPseudoUnitaryConjugate D) :
    HasPseudoUnitaryConjugate C := by
  obtain ⟨σ,p⟩ := h
  exact ⟨σ,pseudoUnitary_conjugate_of_full F σ p⟩

/-- If the target has a pseudo-unitary conjugate, its global dimension
field contains the global dimension field of the source. -/
theorem HasPseudoUnitaryConjugate.globalDimField_le (h : HasPseudoUnitaryConjugate D) :
    ℚ⟮globalDim ℂ C⟯ ≤ ℚ⟮globalDim ℂ D⟯ := by
  apply adjoin_simple_le_iff.mpr
  let := SimpleClass.fintype ℂ C
  rw [FusionCategory.intrinsicDim_eq ℂ C (simpleDoubleDualIso ℂ)]
  unfold categoricalDimOfIso
  apply sum_mem
  intro i _
  obtain ⟨_,t,n,_⟩ := norm_image F i.rep (simpleDoubleDualIso ℂ i)
  rw [← n]
  exact h.squaredNorm_mem t

end Full

end CatLib

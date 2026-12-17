/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:50:16 +08:00
-/
module

public import CatLib.FusionCategory.Symmetric.DeligneGeneral
public import CatLib.FusionCategory.Symmetric.Dominant
public import CatLib.FusionCategory.Symmetric.TannakianSubcategory
public import CatLib.FusionCategory.Symmetric.GroupTheoretical
public import CatLib.FusionCategory.Symmetric.FreeSummands
public import CatLib.FusionCategory.Symmetric.NaturalDimension
public import CatLib.TensorCategory.Tannaka.FiniteFreeTarget

/-! # Consequences of symmetric reconstruction in characteristic zero -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter Limits
open scoped FiniteVectorSpaces
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
universe u v w

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]

/-- EGNO 9.9.31. Dominance detects the absence of an odd part. -/
theorem isTannakian_iff_of_dominant_over {C D : Type*} [Category* C] [Category* D]
    [FusionCategory k C] [FusionCategory k D] [SymmetricCategory C] [SymmetricCategory D]
    (F : C ⥤ D) [F.Braided] [F.Linear k] [F.Additive] (dom : IsDominant F) :
    IsTannakian k C ↔ IsTannakian k D :=
  ⟨fun h => IsTannakian.of_dominant_of_super k F dom h (isSuperTannakian_of_symmetric_over k D),
    IsTannakian.of_braided k F⟩

/-- A homogeneous object in the neutral component needs no sign correction. -/
theorem Parity.dimension_neutral {C : Type*} [Category* C] [FusionCategory k C]
    [SymmetricCategory C] [Fintype (SimpleClass C)] (p : Parity C)
    (hp : letI := p.koszul k; IsPositiveSymmetricOver k C)
    {X : C} (h : (p.grading k).component k C 1 X) :
    ∃ d : ℕ, symmetricDimension k X = d := by
  obtain ⟨d,e,_⟩ := (letI := p.koszul k; IsPositiveSymmetricOver.dimensions hp X)
  refine ⟨d, ?_⟩
  have eq := (p.dimension_koszul k X).symm.trans e
  rwa [p.app_of_component k h, Units.val_one, Int.cast_one, one_smul,
    ribbonTrace_id_eq_symmetricDimension] at eq

/-- EGNO 9.9.32(i). The index-two alternative contradicts oddness. -/
theorem isTannakian_of_odd_fpDim_over {C : Type*} [Category* C] [FusionCategory k C]
    [SymmetricCategory C] {n : ℕ} (dim : fusionGlobalFPDim (C := C) k = n)
    (odd : Odd n) : IsTannakian k C := by
  let := SimpleClass.fintype k C
  obtain ⟨p,hp⟩ := exists_positive_symmetry_over k C
  have all := (p.grading k).neutral_eq_top_of_odd_fpDim (integral_of_symmetric_over k) dim odd
  apply IsPositiveSymmetricOver.isTannakian
  intro i
  have hi : (p.grading k).neutralClasses.mem i := by rw [all]; trivial
  exact p.dimension_neutral k hp (((p.grading k).component_simple_rep 1 i).mpr hi)

variable {C : Type u} [Category.{v} C] [FusionCategory k C] [SymmetricCategory C]

/-- The neutral category of a positive sign correction is Tannakian. -/
theorem Parity.neutral_isTannakian_over [Fintype (SimpleClass C)] (p : Parity C)
    (hp : letI := p.koszul k; IsPositiveSymmetricOver k C) :
    IsTannakian k (p.grading k).neutralClasses.Category := by
  let S := (p.grading k).neutralClasses
  apply IsPositiveSymmetricOver.isTannakian
  intro i
  rw [← symmetricDimension_map k S.property.ι i.rep]
  exact p.dimension_neutral k hp (X := i.rep.obj) i.rep.property

/-- Above Frobenius–Perron dimension two, the neutral category of the
sign grading is nontrivial, whether or not the odd component is present. -/
theorem exists_nontrivial_tannakian_of_symmetric_over (large : 2 < fusionGlobalFPDim (C := C) k) :
    letI := BraidedFusionCategory.ofExisting k C
    HasNontrivialTannakianSubcategory k C := by
  let := SimpleClass.fintype k C
  obtain ⟨p,h⟩ := exists_positive_symmetry_over k C
  let S := (p.grading k).neutralClasses
  have gt : 1 < S.fpDim := by
    rcases (p.grading k).neutral_eq_top_or_twice_fpDim with all | twice
    · rw [show S = ⊤ from all,ClosedSimpleClasses.fpDim_top]
      linarith
    · change fusionGlobalFPDim (C := C) k = 2 * S.fpDim at twice
      linarith
  let := SymmetricFusionCategory.ofExisting k S.Category
  exact ⟨S.Category,inferInstance,inferInstance,p.neutral_isTannakian_over k h,gt,
    ⟨{ F := S.property.ι, ff := S.property.fullyFaithfulι }⟩⟩

/-- Changing the symmetry preserves the underlying tensor category. -/
theorem groupTheoretical_of_symmetric_over : IsGroupTheoreticalFusion k C := by
  obtain ⟨p,h⟩ := exists_tannakian_koszul k C
  let := p.koszul k
  exact IsTannakian.groupTheoretical h

/-- EGNO 9.10.11. One connected étale algebra suffices for the entire category. -/
theorem IsPositiveSymmetricOver.exists_trivializingAlgebra (pos : IsPositiveSymmetricOver k C) :
    ∃ (A : C) (_ : MonObj A) (et : IsConnectedEtaleAlgebraObject k A),
      TrivializesByFreeModules k A et :=
  pos.isTannakian.exists_trivializingAlgebra k

/-- EGNO 9.10.10 for algebra objects in the fusion category. -/
theorem IsPositiveSymmetricOver.isZero_free_complement (pos : IsPositiveSymmetricOver k C)
    (A : C) [MonObj A] (X : C) {d : ℕ} (dim : symmetricDimension k X = d)
    (N : RightModules A) (split : (rightModuleMonad A).free.obj X ≅
      (⨁ fun _ : Fin d => (rightModuleMonad A).free.obj (𝟙_ C)) ⊞ N) :
    IsZero N := by
  apply RightModules.isZero_complement_of_full_rank (k := k) A X _ N split
  obtain ⟨n,hn,fp⟩ := pos.dimensions X
  rwa [← show n = d by exact_mod_cast hn.symm.trans dim]

/-- EGNO 9.10.13. The coefficient algebra may be taken to be k itself. -/
theorem exists_braided_finiteFree_of_positive_over (positive : IsPositiveSymmetricOver k C) :
    ∃ (F : C ⥤ FGModuleCat.{w} k) (_ : F.Braided) (_ : F.Additive) (_ : F.Linear k),
      IsTensorFunctor k F ∧ ∀ X, symmetricDimension k X = Module.finrank k (F.obj X) := by
  obtain ⟨G, _, h⟩ := positive.isTannakian
  let : FusionCategory k (FGModuleCat.{w} k) := FusionCategory.ofExisting k _
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
  let : Simple (𝟙_ (FGModuleCat.{w} k)) := FusionCategory.simpleUnit k
  let (X : C) : Projective X := projective_of_semisimple (IsMultifusionCategory.semisimple k) X
  let : Limits.PreservesFiniteColimits h.finiteTarget := (exact_of_all_projective h.finiteTarget).2
  exact ⟨h.finiteTarget, inferInstance, inferInstance, inferInstance,
    isTensorFunctor_of_rightExactMonoidal k _ (Simple.not_isZero _), h.symmetricDimension_eq_finrank⟩

variable (C)

/-- The natural dimension criterion for an ordinary symmetric fiber functor. -/
theorem isTannakian_iff_symmetricDimension_nat_over :
    IsTannakian k C ↔ ∀ X : C, ∃ d : ℕ, symmetricDimension k X = d :=
  ⟨IsTannakian.symmetricDimension_nat, fun h =>
    IsPositiveSymmetricOver.isTannakian (fun i => h i.rep)⟩

/-- The exterior power criterion in the fusion case. -/
theorem isTannakian_iff_exists_isZero_exteriorPower_over :
    IsTannakian k C ↔ ∀ X : C, ∃ n : ℕ, 0 < n ∧ IsZero (exteriorPower k X n) :=
  (isTannakian_iff_symmetricDimension_nat_over k C).trans
    (symmetricDimension_nat_iff_exists_isZero_exteriorPower k C)

end CatLib

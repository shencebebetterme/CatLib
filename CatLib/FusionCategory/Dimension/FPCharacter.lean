/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 18:04:41 +08:00
-/
module

public import CatLib.FusionCategory.FusionCategoryIntegrality
public import CatLib.TensorCategory.Exactness.ProjectiveTensorPairing
public import CatLib.CategoryTheory.Abelian.DeligneSemisimple

/-! # The Frobenius–Perron character on the Grothendieck ring

The uniqueness of the nonnegative character gives functoriality for additive
functors between fusion categories preserving the unit and tensor up to isomorphism.
See EGNO, *Tensor Categories*, Propositions 3.3.6 and 4.5.7.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped Classical

variable (k : Type*) [Field k] [IsAlgClosed k] {C D : Type*}
  [Category* C] [FusionCategory k C]

/-- The real Frobenius–Perron character on the ring of classes of actual objects. -/
def fusionFPCharacter : GrothendieckRing C →+* ℝ := by
  let := FiniteAbelianCategory.finite_simples (C := C) (k := k)
  let := Fintype.ofFinite (SimpleClass C)
  let B := fusionBasedRingData (C := C) k
  have u := (fusionBasedRingData_isFusion (C := C) k).2
  exact (B.fpDimRingHom u (B.isTransitive_of_unital u)).comp (grothendieckFusionEquiv k).toRingHom

@[simp] theorem fusionFPCharacter_of (X : C) :
    fusionFPCharacter k (GrothendieckRing.of X) = fusionFPDim k X := by
  let := FiniteAbelianCategory.finite_simples (C := C) (k := k)
  let := Fintype.ofFinite (SimpleClass C)
  change (fusionBasedRingData k).fpDim (grothendieckFusionEquiv k (GrothendieckRing.of X)) = _
  rw [grothendieckFusionEquiv_of, fusionFPDim_eq_basedRing]

/-- Nonnegativity on simple representatives characterizes the dimension on every object. -/
theorem fusionFPDim_unique (χ : GrothendieckRing C →+* ℝ)
    (hn : ∀ i : SimpleClass C, 0 ≤ χ (GrothendieckRing.of i.rep)) (X : C) :
    χ (GrothendieckRing.of X) = fusionFPDim k X := by
  let := FiniteAbelianCategory.finite_simples (C := C) (k := k)
  let := Fintype.ofFinite (SimpleClass C)
  let B := fusionBasedRingData (C := C) k
  let E := grothendieckFusionEquiv (C := C) k
  let ψ := Complex.ofRealHom.comp (χ.comp E.symm.toRingHom)
  have u := (fusionBasedRingData_isFusion (C := C) k).2
  have pos (i : SimpleClass C) : ∃ t : ℝ, 0 ≤ t ∧ ψ (B.basis i) = (t : ℂ) := by
    refine ⟨_, hn i, ?_⟩
    change (χ (E.symm (fusionClassBasis k i)) : ℂ) = _
    rw [← fusionObjectClass_rep, ← grothendieckFusionEquiv_of]
    exact congrArg (fun z => (χ z : ℂ)) (E.symm_apply_apply _)
  have h := B.eq_fpDim_of_nonnegative u (B.isTransitive_of_unital u) ψ pos (E (GrothendieckRing.of X))
  rw [fusionFPDim_eq_basedRing]
  apply Complex.ofReal_injective
  change (χ (E.symm (E (GrothendieckRing.of X))) : ℂ) = (B.fpDim (E (GrothendieckRing.of X)) : ℂ) at h
  rw [E.symm_apply_apply] at h
  simpa only [E, grothendieckFusionEquiv_of] using h

theorem fusionFPDim_iso {X Y : C} (e : X ≅ Y) : fusionFPDim k X = fusionFPDim k Y := by
  rw [← fusionFPCharacter_of, ← fusionFPCharacter_of, GrothendieckRing.of_iso e]

theorem fusionFPDim_tensor (X Y : C) :
    fusionFPDim k (X ⊗ Y) = fusionFPDim k X * fusionFPDim k Y := by
  simpa only [GrothendieckRing.of_tensor, map_mul, fusionFPCharacter_of] using
    (fusionFPCharacter_of k (X ⊗ Y)).symm

/-- Sum the squared dimensions using any finite numbering of the simple classes. -/
theorem fusionGlobalFPDim_numbering {I : Type*} [Fintype I] (e : I ≃ SimpleClass C) :
    fusionGlobalFPDim (C := C) k = ∑ i, fusionFPDim k (e i).rep ^ 2 := by
  let := FiniteAbelianCategory.finite_simples (C := C) (k := k)
  let := Fintype.ofFinite (SimpleClass C)
  exact (e.sum_comp (fun i => fusionFPDim k i.rep ^ 2)).symm

/-- Every simple representative has strictly positive Frobenius–Perron dimension. -/
theorem fusionFPDim_rep_pos (i : SimpleClass C) : 0 < fusionFPDim k i.rep := by
  let := FiniteAbelianCategory.finite_simples (C := C) (k := k)
  let := Fintype.ofFinite (SimpleClass C)
  rw [fusionFPDim_eq_basedRing, fusionObjectClass_rep]
  let B := fusionBasedRingData (C := C) k
  have u := (fusionBasedRingData_isFusion (C := C) k).2
  exact B.fpDim_basis_pos u (B.isTransitive_of_unital u) i

/-- A simple object and its right dual have the same Frobenius–Perron dimension. -/
theorem fusionFPDim_dual_rep (i : SimpleClass C) :
    fusionFPDim k (i.repᘁ : C) = fusionFPDim k i.rep := by
  let := FiniteAbelianCategory.finite_simples (C := C) (k := k)
  let := Fintype.ofFinite (SimpleClass C)
  let := simple_rightDual k i.rep
  rw [← fusionFPDim_iso k (SimpleClass.repOfIso (i.repᘁ : C))]
  change fusionFPDim k (fusionDualClass k i).rep = _
  rw [fusionFPDim_eq_basedRing, fusionFPDim_eq_basedRing, fusionObjectClass_rep, fusionObjectClass_rep]
  exact (fusionBasedRingData (C := C) k).fpDim_dual i

variable [Category* D] [FusionCategory k D]

/-- An additive functor preserving tensor products and the unit up to isomorphism
preserves the Frobenius–Perron dimension of every object. -/
theorem fusionFPDim_map (F : C ⥤ D) [F.Additive]
    (tensor : ∀ X Y, F.obj (X ⊗ Y) ≅ F.obj X ⊗ F.obj Y) (unit : F.obj (𝟙_ C) ≅ 𝟙_ D) (X : C) :
    fusionFPDim k (F.obj X) = fusionFPDim k X := by
  let (X : C) : Projective X := projective_of_semisimple (IsMultifusionCategory.semisimple (k := k)) X
  obtain ⟨_, _⟩ := exact_of_all_projective F
  let χ := fusionFPCharacter (C := D) k
  let ρ := GrothendieckRing.lift (fun X => χ (GrothendieckRing.of (F.obj X)))
    (fun e => congrArg χ (GrothendieckRing.of_iso (F.mapIso e)))
    (fun S h => (congrArg χ (GrothendieckRing.of_shortExact (S.map F) (h.map_of_exact F))).trans (map_add ..))
    (fun X Y => by rw [GrothendieckRing.of_iso (tensor X Y), GrothendieckRing.of_tensor, map_mul])
    (by rw [GrothendieckRing.of_iso unit, GrothendieckRing.of_unit, map_one])
  have eval (Y : C) : ρ (GrothendieckRing.of Y) = fusionFPDim k (F.obj Y) := by
    simp [ρ, χ]
  rw [← eval]
  exact fusionFPDim_unique k ρ (fun i => by rw [eval]; exact ENNReal.toReal_nonneg) X

end CatLib

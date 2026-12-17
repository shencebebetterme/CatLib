/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 18:23:42 +08:00
-/
module

public import CatLib.FusionRing.Table.CodegreeMatrix
public import CatLib.FusionCategory.Dimension.PositiveCharacter
public import CatLib.TensorCategory.Pivotal.SimpleDimension
public import CatLib.FusionCategory.Center.CharacterProjector

/-! # The two global dimensions as roots of the ordinary Casimir polynomial -/
@[expose] public section
noncomputable section
namespace CatLib
open Matrix
open CategoryTheory CategoryTheory.MonoidalCategory CatLib CatLib.FusionCenter CatLib.CharacterProjector Polynomial
open scoped Classical
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- Any choice of double-dual comparisons gives the spherical dimension. -/
theorem intrinsic_eq_spherical (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep)
    (p : PivotalStructure C) (hs : p.IsSpherical) :
    categoricalDimOfIso ℂ s=∑ i : SimpleClass C,pivotalDimension ℂ p i.rep^2 := by
  rw [categoricalDimOfIso_independent ℂ s (fun i => p.iso.app i.rep)]
  unfold categoricalDimOfIso
  apply Finset.sum_congr (by ext; simp)
  intro i _
  apply squaredNorm_of_balanced
  change p.dim i.rep = leftQuantumTrace (rightAdjointMate (p.iso.inv.app i.rep))
  exact (hs i.rep).trans (congrArg leftQuantumTrace
    (pivotal_dual_component p (Iso.ext (pivotal_unit_component p)) i.rep))

/-- The spherical and Perron characters are Casimir eigenvectors, each with
nonzero unit coordinate. They therefore restrict to the neutral component
of any grading. -/
theorem category_dimension_eigenvectors {n : ℕ} (e : Fin n ≃ SimpleClass C)
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep)
    (p : PivotalStructure C) (hs : p.IsSpherical) :
    let eigen := fun z : ℂ => ∃ v : Fin n → ℂ, v (e.symm (fusionUnitClass ℂ)) ≠ 0 ∧
      (categoryTable ℂ e).codegreeMatrix.map (Int.castRingHom ℂ) *ᵥ v = z • v
    eigen (categoricalDimOfIso ℂ s) ∧ eigen (fusionGlobalFPDim (C:=C) ℂ) := by
  dsimp only
  rw [intrinsic_eq_spherical s p hs]
  constructor
  · rw [←e.sum_comp (fun i : SimpleClass C => pivotalDimension ℂ p i.rep^2)]
    refine ⟨fun j => pivotalDimension ℂ p (e j).rep, ?_, (categoryTable_laws ℂ e).character_eigen _ ?_ ?_⟩
    · simp only [Equiv.apply_symm_apply,←pivotalCharacter_of,
        GrothendieckRing.of_iso (fusionUnitClassRepIso (C:=C) ℂ),GrothendieckRing.of_unit,map_one]
      exact one_ne_zero
    · intro i
      rw [e.apply_symm_apply]
      let := simple_rightDual ℂ (e i).rep
      apply congrArg (TensorCategory.unitEndEquiv (k:=ℂ) (C:=C)).symm
      exact (pivotalDimension_iso p (SimpleClass.repOfIso ((e i).repᘁ : C))).trans (hs _).symm
    · intro i j
      have h := congrArg (pivotalCharacter p) (categoryTable_grothendieck_mul ℂ e i j)
      simpa [zsmul_eq_mul] using h
  · obtain ⟨d,hd⟩ := (categoryTable_laws ℂ e).exists_dimensionCharacter
    rw [←categoryTable_globalFPDim ℂ e,hd.globalFPDim_eq,Complex.ofReal_sum]
    simp_rw [Complex.ofReal_pow]
    refine ⟨fun j => (d j:ℂ), Complex.ofReal_ne_zero.mpr (hd.positive _).ne',
      (categoryTable_laws ℂ e).character_eigen _ ?_ ?_⟩
    · intro i
      apply congrArg ((↑) : ℝ → ℂ)
      simpa only [←hd.fpDim_eq] using (categoryTable_laws ℂ e).fpDim_dual i
    · intro i j
      exact_mod_cast hd.map_mul i j

/-- For a spherical category of any rank both dimensions are roots of the
ordinary Casimir polynomial and their quotient is an algebraic integer. -/
theorem category_dimension_roots {n : ℕ} (e : Fin n ≃ SimpleClass C)
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep)
    (p : PivotalStructure C) (hs : p.IsSpherical) :
    let P := (categoryTable ℂ e).codegreeMatrix.charpoly
    let E := categoricalDimOfIso ℂ s
    let D := fusionGlobalFPDim (C:=C) ℂ
    aeval E P=0 ∧ aeval (D:ℂ) P=0 ∧ IsIntegral ℤ (E/(D:ℂ)) := by
  let M := (categoryTable ℂ e).codegreeMatrix
  have root (z : ℂ) (h : ∃ v : Fin n → ℂ, v (e.symm (fusionUnitClass ℂ)) ≠ 0 ∧
      M.map (Int.castRingHom ℂ) *ᵥ v = z • v) : aeval z M.charpoly=0 := by
    obtain ⟨v,vu,hv⟩ := h
    have sp := PositiveBasis.spectrum_integer_matrix M z
    rw [show (fun a b : Fin n => Classical.propDecidable (a=b)) = inferInstanceAs (DecidableEq (Fin n)) from Subsingleton.elim ..] at sp
    apply sp.mp
    exact (mem_spectrum_iff_mulVec_eigen _ _).mpr
      ⟨v,fun eq => vu (congrFun eq _),hv⟩
  obtain ⟨a,b⟩ := category_dimension_eigenvectors e s p hs
  exact ⟨root _ a,root _ b,by rw [intrinsic_eq_spherical s p hs]; exact spherical_global_dimension_quotient p hs⟩

end CatLib

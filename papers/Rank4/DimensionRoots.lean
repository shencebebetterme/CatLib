module

public import CatLib.FusionRing.Table.CodegreeMatrix
public import CatLib.Classification.RankFour.DimensionCutoff
public import CatLib.FusionCategory.Dimension.GaloisConjugate
public import CatLib.FusionCategory.Sphericalization.IntrinsicField
public import CatLib.FusionCategory.Center.CharacterProjector

/-! # The two global dimensions as roots of the ordinary Casimir polynomial -/
@[expose] public section
noncomputable section
namespace Papers.Rank4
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

/-- For a spherical category of any rank both dimensions are roots of the
ordinary Casimir polynomial and their quotient is an algebraic integer. -/
theorem category_dimension_roots {n : ℕ} (e : Fin n ≃ SimpleClass C)
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep)
    (p : PivotalStructure C) (hs : p.IsSpherical) :
    let P := (categoryTable ℂ e).codegreeMatrix.charpoly
    let E := categoricalDimOfIso ℂ s
    let D := fusionGlobalFPDim (C:=C) ℂ
    aeval E P=0 ∧ aeval (D:ℂ) P=0 ∧ IsIntegral ℤ (E/(D:ℂ)) := by
  dsimp only
  rw [intrinsic_eq_spherical s p hs]
  refine ⟨?_,?_,spherical_global_dimension_quotient p hs⟩
  · rw [←e.sum_comp (fun i : SimpleClass C => pivotalDimension ℂ p i.rep^2)]
    apply (categoryTable_laws ℂ e).character_root (fun j => pivotalDimension ℂ p (e j).rep)
    · intro all
      have z := congrFun all (e.symm (fusionUnitClass ℂ))
      simp only [Equiv.apply_symm_apply,Pi.zero_apply,←pivotalCharacter_of,
        GrothendieckRing.of_iso (fusionUnitClassRepIso (C:=C) ℂ),GrothendieckRing.of_unit,map_one] at z
      exact one_ne_zero z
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
    apply (categoryTable_laws ℂ e).character_root (fun i => (d i:ℂ))
    · intro all
      let i := e.symm (fusionUnitClass ℂ)
      exact (Complex.ofReal_ne_zero.mpr (hd.positive i).ne') (congrFun all i)
    · intro i
      apply congrArg ((↑) : ℝ → ℂ)
      simpa only [←hd.fpDim_eq] using (categoryTable_laws ℂ e).fpDim_dual i
    · intro i j
      exact_mod_cast hd.map_mul i j

end Papers.Rank4

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 21:38:39 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.FusionCategory.Sphericalization.RepresentationCodegrees
public import CatLib.FusionCategory.Sphericalization.FiniteSearch
public import CatLib.FusionCategory.Sphericalization.IntrinsicPolynomial
public import CatLib.FusionCategory.Sphericalization.IntrinsicCompositum
public import CatLib.NumberTheory.DNumberTraceNorm

/-! # A numerical obstruction to nonspherical categorification

The hypotheses on a candidate involve only two multiplication tables, their
unit and dual labels, and the numbers D and E. Irreducible representations
of any positive dimension may be used in the ordinary and signed sectors.
A common basis sign choice descends the actual cover.
-/
@[expose] public section
noncomputable section
namespace CatLib.IntrinsicSphericalization
open CategoryTheory CharacterProjector FusionCenter SignedTensorSearch Polynomial IntermediateField
open scoped IntermediateField

/-- Conditions on a candidate signed lift, independent of a particular
category. Its formal codegree tests use the dual basis label. -/
structure NumericalConditions {r : ℕ} (N : FusionTable r) (T : Tensor r) (unit : Fin r)
    (dual : Fin r → Fin r) (D E : ℂ) : Prop where
  entries : ∀ i j k, |T i j k| ≤ (N i j k : ℤ) ∧ T i j k ≡ (N i j k : ℤ) [ZMOD 2]
  associative : SignedTensorSearch.Associative T
  intrinsic : IsDNumber E
  fieldDegree : Module.finrank ℚ (ℚ⟮E⟯ ⊔ ℚ⟮D⟯ : IntermediateField ℚ ℂ) ≤ r
  factor : minpoly ℤ E ∣ (signedSquareMatrix T).charpoly
  characters : ∀ d : Fin r → ℂ, d unit=1 →
    ( (∀ i j, d i*d j=∑ k,(N i j k : ℂ)*d k) ∨ (∀ i j, d i*d j=∑ k,(T i j k : ℂ)*d k) ) →
    let h := ∑ i, d i*d (dual i)
    IsDNumber h ∧ IsIntegral ℤ (E/h)
  irreducibles : ∀ (signed : Bool) (n : ℕ) (d : Fin r → Module.End ℂ (Fin (n+1) → ℂ)), d unit=1 →
    (∀ i j, d i*d j=∑ k, (if signed then T i j k else (N i j k : ℤ)) • d k) →
    (∀ W : Submodule ℂ (Fin (n+1) → ℂ), (∀ i v, v ∈ W → d i v ∈ W) → W=⊥ ∨ W=⊤) →
    let h := tableCodegree dual d
    IsDNumber h ∧ IsIntegral ℤ (E/h)

/-- The norm/trace divisibility uses the actual field trace and norm in
ℚ(E), with an integer witness for the quotient. -/
theorem NumericalConditions.norm_dvd_trace {r : ℕ} {N : FusionTable r} {T : Tensor r}
    {unit : Fin r} {dual : Fin r → Fin r} {D E : ℂ} (conditions : NumericalConditions N T unit dual D E) :
    ∃ m : ℤ, Algebra.trace ℚ ℚ⟮E⟯ (AdjoinSimple.gen ℚ E) ^ Module.finrank ℚ ℚ⟮E⟯ =
      Algebra.norm ℚ (AdjoinSimple.gen ℚ E) * (m : ℚ) :=
  conditions.intrinsic.norm_dvd_trace_pow

/-- Absolute norms of character codegrees give integer tests even when
their minimal polynomials have different degrees. -/
theorem NumericalConditions.codegree_norm {r : ℕ} {N : FusionTable r} {T : Tensor r}
    {unit : Fin r} {dual : Fin r → Fin r} {D E : ℂ} (conditions : NumericalConditions N T unit dual D E)
    (d : Fin r → ℂ) (hu : d unit = 1)
    (mult : (∀ i j, d i*d j=∑ k,(N i j k : ℂ)*d k) ∨ (∀ i j, d i*d j=∑ k,(T i j k : ℂ)*d k))
    (nz : (∑ i, d i*d (dual i)) ≠ 0) :
    let h := ∑ i, d i*d (dual i)
    ((minpoly ℤ h).coeff 0).natAbs ^ (minpoly ℤ E).natDegree ∣
      ((minpoly ℤ E).coeff 0).natAbs ^ (minpoly ℤ h).natDegree := by
  obtain ⟨dn,quot⟩ := conditions.characters d hu mult
  exact dn.minpoly_norm_dvd_of_quotient nz conditions.intrinsic.choose quot

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- The actual intrinsic dimension and signed lift satisfy every numerical
condition above, for any numbering of the simple classes. -/
theorem actual_numericalConditions {r : ℕ} (e : Fin r ≃ SimpleClass C)
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep) :
    NumericalConditions (categoryTable ℂ e) (signedTensor e) (e.symm (fusionUnitClass ℂ))
      (fun i => e.symm (fusionDualClass ℂ (e i))) (fusionGlobalFPDim (C := C) ℂ : ℂ) (categoricalDimOfIso ℂ s) := by
  refine ⟨signedTensor_bounds e,signedTensor_assoc e,intrinsicDimension_isDNumber s,?_,
    intrinsicMinpoly_dvd_squareMatrix e s,?_,?_⟩
  · simpa only [← Fintype.card_congr e,Fintype.card_fin] using globalDimensions_degree_le_rank s
  · intro d unit mult
    let δ (i : SimpleClass C) := d (e.symm i)
    have mass : ∑ i, δ i * δ (fusionDualClass ℂ i) = ∑ i, d i * d (e.symm (fusionDualClass ℂ (e i))) := by
      rw [← e.sum_comp]
      simp [δ]
    rcases mult with ordinary|signed
    · obtain ⟨χ,row⟩ := ModularDimension.character_of_table e d (unit.trans_ne one_ne_zero) ordinary
      have dual (i : Fin r) : χ (GrothendieckRing.of ((e i).repᘁ : C)) = d (e.symm (fusionDualClass ℂ (e i))) := by
        let g : (fusionDualClass ℂ (e i)).rep ≅ ((e i).repᘁ : C) := @SimpleClass.repOfIso _ _ _ _ (simple_rightDual ℂ _)
        rw [← GrothendieckRing.of_iso g, ← row, e.apply_symm_apply]
      have eq : dualCodegree χ = ∑ i, d i * d (e.symm (fusionDualClass ℂ (e i))) := by
        unfold dualCodegree
        rw [← e.sum_comp]
        simp only [row,dual]
      exact eq ▸ ⟨ordinaryCodegree_isDNumber χ,intrinsicDimension_div_ordinaryCodegree s χ⟩
    · have product (i j : SimpleClass C) : δ i * δ j =
          ∑ l, (RankFour.DualPairCover.signedCoefficient C i j l : ℂ) * δ l := by
        obtain ⟨i,rfl⟩ := e.surjective i
        obtain ⟨j,rfl⟩ := e.surjective j
        rw [← e.sum_comp]
        simpa [δ,signedTensor] using signed i j
      exact mass ▸ ⟨signedCodegree_isDNumber δ unit product,intrinsicDimension_div_signedCodegree s δ unit product⟩

  · intro signed n d unit mult irr
    let δ (i : SimpleClass C) := d (e.symm i)
    have product (i j : SimpleClass C) : δ i * δ j = ∑ l,
        (if signed then RankFour.DualPairCover.signedCoefficient C i j l else (fusionMultiplicity ℂ i.rep j.rep l.rep : ℤ)) • δ l := by
      obtain ⟨i,rfl⟩ := e.surjective i
      obtain ⟨j,rfl⟩ := e.surjective j
      rw [←e.sum_comp]
      simpa [δ,signedTensor,categoryTable] using mult i j
    have irreducible (W : Submodule ℂ (Fin (n+1) → ℂ)) (stable : ∀ i v, v ∈ W → δ i v ∈ W) : W=⊥ ∨ W=⊤ := by
      apply irr W
      intro i
      simpa only [δ,e.symm_apply_apply] using stable (e i)
    have eq : tableCodegree (fusionDualClass ℂ) δ = tableCodegree (fun i => e.symm (fusionDualClass ℂ (e i))) d := by
      unfold tableCodegree
      rw [← e.sum_comp]
      simp [δ]
    exact eq ▸ sectorCodegree_conditions s signed δ unit product irreducible

/-- If all numerically possible signed lifts admit basis signs recovering
the ordinary tensor, a spherical structure exists on the category. -/
theorem spherical_of_numerical_obstruction {r : ℕ} (e : Fin r ≃ SimpleClass C)
    (eliminate : ∀ (T : Tensor r) (E : ℂ),
      NumericalConditions (categoryTable ℂ e) T (e.symm (fusionUnitClass ℂ))
        (fun i => e.symm (fusionDualClass ℂ (e i))) (fusionGlobalFPDim (C := C) ℂ : ℂ) E →
      Saturated (categoryTable ℂ e) T) : AdmitsSphericalStructure C :=
  spherical_of_saturated_tensor e (eliminate _ _ (actual_numericalConditions e
    (fun i => RankFour.DualPairCover.comparison.app i.rep)))

end CatLib.IntrinsicSphericalization

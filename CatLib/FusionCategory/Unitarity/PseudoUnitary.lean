/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 11:02:38 +08:00
-/
module

public import CatLib.FusionCategory.Unitarity.ClosureBound
public import CatLib.FusionCategory.Sphericalization.PositivePivot
public import CatLib.FusionCategory.Dimension.UnitaryRibbon
public import CatLib.FusionCategory.Unitarity.Braiding.Inverse

/-! # Unitary fusion categories are pseudo-unitary

Orthogonalizing a decomposition of a product shows that standard dimensions
are supermultiplicative. Minimize their ratio to Frobenius–Perron dimensions
to get the reverse of the usual bound on intrinsic squared norms. With a
braiding this supplies existence in Galindo's Theorem 3.5.
-/

@[expose] public section
noncomputable section
open CategoryTheory Category Limits MonoidalCategory
namespace CatLib.Unitary
open CStarCategory DualitySolution FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {C : Type*} [Category* C] [UnitaryFusionCategory C]

/-- Standard solutions have positive common closure on simples. -/
theorem positive_closures (X : C) [Simple X] :
    ∃ (p : ExactPairing X (Xᘁ : C)) (d : ℝ), 0 < d ∧ Closures p d := by
  obtain ⟨p,h⟩ := exists_standard X
  have nz := (@exactPairing_maps_ne_zero C _ _ _ _ _ _ p (id_nonzero X)).1
  obtain ⟨d,pos,cup⟩ := UnitaryFusionCategory.positive_length_sq p.coevaluation' nz
  refine ⟨p,d,pos,cup,?_⟩
  simpa [cupClosure,capClosure,cup] using (h (𝟙 X)).symm

/-- Orthogonalization preserves the labels of this decomposition. -/
theorem decomposition_bound
    {p : ∀ i : SimpleClass C, ExactPairing i.rep (i.repᘁ : C)}
    {d : SimpleClass C → ℝ} (pos : ∀ i, 0 < d i) (h : ∀ i, Closures (p i) (d i))
    (i j : SimpleClass C) {n : ℕ} {v : Fin n → SimpleClass C}
    (e : i.rep ⊗ j.rep ≅ ⨁ fun a => (v a).rep) :
    ∑ a, d (v a) ≤ d i * d j := by
  let S (a : Fin n) := (v a).rep
  let R : Resolution S (i.rep ⊗ j.rep) := {
    proj := fun a => e.hom ≫ biproduct.π S a
    incl := fun a => biproduct.ι S a ≫ e.inv
    self := fun _ => by simp
    other := fun {a b} ne => by simp [biproduct.ι_π_ne _ ne]
    total := by
      simp only [Category.assoc,← Preadditive.comp_sum]
      simp only [← Category.assoc (biproduct.π S _),← Preadditive.sum_comp,biproduct.total,
        Category.id_comp,Iso.hom_inv_id] }
  let (a : Fin n) : Simple ((v a).repᘁ : C) := simple_rightDual ℂ _
  refine sum_le_closure (S := S) (V := fun a => ((v a).repᘁ : C)) ((h i).tensor (h j))
    (fun a => p (v a)) (fun a => d (v a)) (fun a => (pos _).le) (fun a => h _)
    R.orthogonal.proj ?_ ?_
  · intro a
    rw [R.orthogonal_proj, R.orthogonal.self]
  · simp_rw [R.orthogonal_proj]
    exact R.orthogonal.total

/-- A minimum ratio argument compares the two dimensions simultaneously
for every label, including nonintegral ones. -/
theorem fpDim_le_standard
    {p : ∀ i : SimpleClass C, ExactPairing i.rep (i.repᘁ : C)}
    {d : SimpleClass C → ℝ} (pos : ∀ i, 0 < d i) (h : ∀ i, Closures (p i) (d i))
    (i : SimpleClass C) : fusionFPDim ℂ i.rep ≤ d i := by
  let := SimpleClass.fintype ℂ C
  let f (j : SimpleClass C) := fusionFPDim ℂ j.rep
  obtain ⟨j,_,min⟩ := Finset.exists_min_image Finset.univ (fun j => d j / f j)
    ⟨i,Finset.mem_univ _⟩
  obtain ⟨n,v,⟨e⟩⟩ := exists_rep_decomposition ℂ (i.rep ⊗ j.rep)
  have le (a : Fin n) : d j / f j * f (v a) ≤ d (v a) :=
    (le_div_iff₀ (fusionFPDim_rep_pos ℂ (v a))).mp (min (v a) (Finset.mem_univ _))
  have sum : ∑ a, f (v a) = f i * f j :=
    (fusionFPDim_of_decomposition ℂ e).symm.trans (fusionFPDim_tensor ℂ _ _)
  have t := (Finset.sum_le_sum (s := Finset.univ) fun a _ => le a).trans
    (decomposition_bound pos h i j e)
  rw [← Finset.mul_sum, sum, mul_comm (f i), ← mul_assoc, div_mul_cancel₀ _
    (fusionFPDim_rep_pos ℂ j).ne', mul_comm (d j)] at t
  exact (mul_le_mul_iff_left₀ (pos j)).mp t

/-- On every simple representative the intrinsic squared norm is the
square of the Frobenius–Perron dimension, for any double-dual identification. -/
theorem squaredNorm_eq_fpDim_sq (i : SimpleClass C) (e : i.rep ≅ (doubleDual C).obj i.rep) :
    squaredNormOfIso ℂ e = (fusionFPDim ℂ i.rep : ℂ) ^ 2 := by
  let := SimpleClass.fintype ℂ C
  choose p d pos h using fun j : SimpleClass C => positive_closures j.rep
  have eq : squaredNormOfIso ℂ e = ((d i ^ 2 : ℝ) : ℂ) := by
    rw [← pairingNorm_eq ℂ (p i) (adjoint (p i)), pairingNorm, Complex.ofReal_pow, pow_two]
    exact congrArg₂ (· * ·) ((pairingTrace_eq_iff _ _ _ _).mpr (h i).cup)
      ((pairingTrace_eq_iff _ _ _ _).mpr (h i).cap)
  have le := squaredNorm_le_fpDim_sq i e
  rw [eq, Complex.ofReal_re] at le
  have ge := pow_le_pow_left₀ (fusionFPDim_rep_pos ℂ i).le (fpDim_le_standard pos h i) 2
  rw [eq, le_antisymm le ge, Complex.ofReal_pow]

/-- Every unitary fusion category is pseudo-unitary, without any braiding. -/
theorem pseudoUnitary (C : Type*) [Category* C] [UnitaryFusionCategory C] :
    IsPseudoUnitary C := by
  let := SimpleClass.fintype ℂ C
  refine ⟨fun i => (BalancedCover.comparison (C := C)).app i.rep, ?_⟩
  unfold categoricalDimOfIso
  rw [fusionGlobalFPDim_eq_sum]
  rw [Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun i _ =>
    (squaredNorm_eq_fpDim_sq i _).trans (Complex.ofReal_pow _ _).symm

/-- Galindo, Theorem 3.5. Automatic unitarity of the braiding (3.2)
and pseudo-unitarity give the unique unitary ribbon for the given dagger. -/
theorem existsUnique_unitaryRibbon [B : BraidedCategory C] :
    ∃! r : RibbonStructure C, IsUnitaryRibbon r := by
  let : UnitaryBraidedFusionCategory C :=
    { (inferInstance : UnitaryFusionCategory C) with
      braided := B
      braiding_unitary := automatic_braiding }
  exact pseudoUnitary_iff_existsUnique_unitaryRibbon.mp (pseudoUnitary C)

end CatLib.Unitary

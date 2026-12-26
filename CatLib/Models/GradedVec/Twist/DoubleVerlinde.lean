/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 14:22:52 +08:00
-/
module

public import CatLib.FusionCategory.Center.Verlinde
public import CatLib.FusionCategory.Grothendieck.EquivalentTables
public import CatLib.Models.GradedVec.Twist.DoubleCharacters

/-! # Fusion coefficients of twisted quantum doubles

Compute dim Hom(M_l,M_i ⊗ M_j) for the induced right modules from the
centralizer characters. Unitarity of the normalized center matrix supplies the
inverse in the Verlinde formula.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwistedDouble
open CategoryTheory FusionCenter TwistedGradedVec
open scoped Classical ComplexConjugate
attribute [local instance] centerRigid fusionCategory_center
variable {G : Type} [Group G] [Fintype G] {ω : G → G → G → ℂˣ}
  (h : IsAssociatorCocycle ω) (n : IsNormalizedAssociator ω)

/-- Finite enumeration of the conjugacy-class and projective-irrep labels,
using finiteness of the simple spectrum of the double. -/
@[instance_reducible] def labelFintype : Fintype (SimpleLabel ω) := by
  let := FiniteAbelianCategory.finite_simples (k := ℂ) (C := Rep h n)
  let := Fintype.ofFinite (SimpleClass (Rep h n))
  exact Fintype.ofEquiv _ (simpleClassification h n).symm

/-- The right module M_i induced from the chosen projective irrep of label i. -/
abbrev labelModule (i : SimpleLabel ω) : Rep h n := simpleModule h n i.2.out

/-- Its dimension d_i = |[g]| dim π in terms of the input label alone. -/
def labelDimension (i : SimpleLabel ω) : ℂ :=
  (Nat.card (conjugatesOf (classRep i.1)) : ℂ) * Module.finrank ℂ i.2.out.space

/-- The image of M_i under the braided equivalence represents the central class i. -/
def labelModuleIso (i : SimpleLabel ω) :
    (centerClassification h n i).rep ≅
      (braidedCenterEquivalence h n).inverse.obj (labelModule h n i) :=
  centerLabelIso h n i ≪≫ (recoveryIso n _).symm

theorem ribbonSimpleDimension_label (i : SimpleLabel ω) :
    ribbonSimpleDimension (centerRibbon h) (centerClassification h n i) = labelDimension i := by
  rw [← ribbonTrace_id_eq_ribbonSimpleDimension]
  refine Eq.trans ?_ (quantumDim_simpleModule h n i.2.out)
  apply congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := Center (TwistedGradedVec ω h))).symm
  have eq := (centerRibbon h).trace_conjugate (labelModuleIso h n i) (𝟙 _)
  rw [Category.id_comp, Iso.inv_hom_id] at eq
  exact eq.symm

/-- The fusion coefficient on a triple of conjugacy-class labels equals
the multiplicity on the corresponding right modules. -/
theorem centerMultiplicity_label (i j l : SimpleLabel ω) :
    fusionMultiplicity ℂ (centerClassification h n i).rep (centerClassification h n j).rep
        (centerClassification h n l).rep =
      fusionMultiplicity ℂ (labelModule h n i) (labelModule h n j) (labelModule h n l) :=
  (fusionMultiplicity_congr ℂ (labelModuleIso h n i) (labelModuleIso h n j)
    (labelModuleIso h n l)).trans (fusionMultiplicity_map ℂ (braidedCenterEquivalence h n).inverse _ _ _)

/-- The finite sum ∑_a Sᵢₐ Sⱼₐ conj(Sₗₐ) / (dₐ/|G|) uses only class sizes
and the characters of the specified projective centralizer representations. -/
def fusionSum [Fintype (SimpleLabel ω)] (i j l : SimpleLabel ω) : ℂ :=
  ∑ a : SimpleLabel ω, labelS i a * labelS j a * conj (labelS l a) /
    (labelDimension a / Fintype.card G)

/-- The centralizer-character formula computes the actual multiplicity
dim Hom_{D^ω(G)}(M_l, M_i ⊗ M_j), independently of the finite enumeration. -/
theorem fusionMultiplicity_label [Fintype (SimpleLabel ω)] (i j l : SimpleLabel ω) :
    (fusionMultiplicity ℂ (labelModule h n i) (labelModule h n j) (labelModule h n l) : ℂ) =
      fusionSum i j l := by
  let e := centerClassification h n
  let := Fintype.ofEquiv G (degreeClasses h)
  let := Fintype.ofEquiv _ e
  rw [← centerMultiplicity_label, center_verlinde (normalizedPivot h) (normalizedPivot_spherical h)
    (centerRibbon h) (centerBraidingTwist_induced _), ← Equiv.sum_comp e]
  simp only [e, normalizedS_label, ribbonSimpleDimension_label, normalizedPivot_sum_sq, fusionSum]

end CatLib.TwistedDouble

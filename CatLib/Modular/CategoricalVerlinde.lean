/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 13:58:12 +08:00
-/
module

public import CatLib.Modular.VerlindeOver
public import CatLib.Modular.FormalCodegree
public import CatLib.Modular.CentralCharge
public import CatLib.Modular.RibbonTwistLevel
public import CatLib.Modular.RibbonLevelField
public import CatLib.FusionCategory.Indicators.TwistLevelField
public import CatLib.TensorCategory.Pivotal.PivotalIntegrality

/-! # The unnormalized categorical S-matrix (EGNO §§8.13–8.15)

We use the positive double braiding. The simple class dual to `i` is
`fusionDualClass ℂ i`. All dimensions here are ribbon dimensions.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter

open CategoryTheory Matrix IntermediateField
open scoped ComplexConjugate Classical IntermediateField
attribute [local instance] centerRigid

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    [Fintype (SimpleClass C)] (r : RibbonStructure C)
local notation "L" => SimpleClass C
local notation "S" => r.sMatrix ℂ
local notation "d" => ribbonSimpleDimension r
local notation "D" => ∑ i : L, (d i) ^ 2

/-- The character of a simple label has algebraic integer values on all simples. -/
theorem hopfLinkRatio_isIntegral (i j : L) : IsIntegral ℤ (S i j / d i) :=
  hopfLinkRatio_isIntegral_over ℂ r i j

/-- A common cyclotomic field for all categorical Hopf links. The level of
the spherical center alone is a common period for both categories. -/
theorem sMatrix_cyclotomic :
    ∃ (n : ℕ) (ζ : ℂ), 0 < n ∧ IsPrimitiveRoot ζ n ∧ ∀ i j : L, S i j ∈ ℚ⟮ζ⟯ := by
  obtain ⟨n, ζ, hn, hζ, _, _, links, _⟩ := ribbonData_cyclotomic ℂ r
  exact ⟨n, ζ, hn, hζ, links⟩

variable (hm : r.IsModular ℂ)
include hm

/-- EGNO 8.14.6 with the algebraic square, specialized to the complex field. -/
theorem ribbonCodegree_isIntegral (i : L) : IsIntegral ℤ (D / d i ^ 2) :=
  ribbonCodegree_isIntegral_over ℂ r hm i

/-- The modular case of EGNO 9.3.5, by multiplying the codegree by the dimension. -/
theorem modularDimension_div_simple (i : L) : IsIntegral ℤ (D / d i) :=
  modularDimension_div_simple_over ℂ r hm i

/-- Categorical orthogonality in the book's normalization. -/
theorem sMatrix_orthogonality (i j : L) :
    ∑ a : L, S i a * S (fusionDualClass ℂ j) a = if i = j then D else 0 :=
  sMatrix_orthogonality_over ℂ r hm i j

/-- EGNO 8.20.16, with the denominator from the errata, for a complex modular
category. Divide each Hopf link by the dimensions of both of its labels. -/
theorem normalized_sMatrix_orthogonality (i j : L) :
    ∑ a : L, (d a) ^ 2 * (S a i / (d a * d i)) *
      (S (fusionDualClass ℂ a) j / (d (fusionDualClass ℂ a) * d j)) =
        if i = j then D / (d i) ^ 2 else 0 :=
  normalized_sMatrix_orthogonality_over ℂ r hm i j

/-- EGNO 8.14.2. The square of S is the global dimension times charge conjugation. -/
theorem sMatrix_square (i j : L) :
    (S * S) i j = if i = fusionDualClass ℂ j then D else 0 :=
  sMatrix_square_over ℂ r hm i j

/-- EGNO 8.14.4 for the actual tensor multiplicities. The dual output
label implements conjugation, and the denominator is the simple dimension. -/
theorem categorical_verlinde (i j m : L) :
    D * (fusionMultiplicity ℂ i.rep j.rep m.rep : ℂ) =
      ∑ a : L, S i a * S j a * S (fusionDualClass ℂ m) a / d a := by
  simp_rw [sMatrix_swap r i, sMatrix_swap r j, sMatrix_swap r (fusionDualClass ℂ m)]
  exact categorical_verlinde_over ℂ r hm i j m

omit hm in
/-- EGNO 8.14.5 in intertwining form. CatLib stores the input simple in the
column of a fusion matrix. Thus the rows of `S` are left eigenvectors, even
before one assumes modularity to make the change of basis invertible. -/
theorem sMatrix_mul_fusionMatrix (i : L) :
    S * (Nat.castRingHom ℂ).mapMatrix (fusionMatrix ℂ i.rep) =
      diagonal (fun a => S i a / d a) * S := by
  simp_rw [sMatrix_swap r i]
  exact sMatrix_mul_fusionMatrix_over ℂ r i

end CatLib.FusionCenter

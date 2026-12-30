/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:36:07 +08:00
-/
module

public import CatLib.Algebra.Bicharacter.Values
public import CatLib.FusionCategory.FusionMultiplicity.Unitary
public import CatLib.Models.GradedHilbert.MarkedTable
public import CatLib.Models.TambaraYamagami.CatalogClasses
public import CatLib.FusionCategory.Unitarity.HilbertEquivalence

/-! # Unitary realizations of all complex Tambara–Yamagami data

The two possible normalizations are both real. Each Fourier entry
of the inverse associator is the conjugate of the forward coefficient
in the transposed channel, for any finite abelian group.
-/

@[expose] public section
noncomputable section
namespace CatLib.TambaraYamagami
open CategoryTheory FusionMultiplicity FusionTable
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

variable {A : Type} [AddCommGroup A] [Fintype A] (χ : A → A → ℂˣ) (τ : ℂ) [pair : IsParameterPair χ τ]

include pair in
theorem IsParameterPair.star_tau : star τ = τ := by
  have c := IsParameterPair.card_mul_sq (χ := χ) (τ := τ)
  have u : (Fintype.card A : ℂ) * (↑(Real.sqrt (Fintype.card A))⁻¹ : ℂ) ^ 2 = 1 := by
    rw [← Complex.ofReal_natCast,← Complex.ofReal_pow,← Complex.ofReal_mul,
      inv_pow,Real.sq_sqrt (by positivity),mul_inv_cancel₀ (by positivity),Complex.ofReal_one]
  have t := mul_left_cancel₀ (IsParameterPair.card_ne_zero (χ := χ) (τ := τ)) (c.trans u.symm)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp t with h|h <;> rw [h] <;> simp

variable [DecidableEq A]

include pair in
theorem star_symbol (a b c d x y : Label A) :
    star (fSymbol χ τ a b c d x y) = fSymbol χ⁻¹ τ a b c d x y := by
  unfold fSymbol
  split
  · split <;> simp [IsSymmetricBicharacter.star_value,IsParameterPair.star_tau χ τ,star_mul']
  · rw [star_zero]

def unitaryModel : GradedHilbert.UnitaryModel (Category χ τ) :=
  Hilbert.ofOrthonormalRecoupling (recoupling χ τ)
    (fun a b c d p q => star_symbol χ τ a b c d p.1 q.1)

variable {n : ℕ} {t : FusionTable n} {u d} {h : t.Laws u d}

/-- Keep the original group labels, independently of their order in the catalog. -/
def CatalogRow.unitary (R : CatalogRow A h) (x : TensorData A) : UnitaryRealization.{1,0} h :=
  h.unitaryRealization (R.tensorModel x).identification (unitaryModel x.χ x.τ)

/-- The row hypothesis alone suffices for unitarizability. The
bicharacter and normalization are extracted from this realization. -/
theorem CatalogRow.unitary_of_table (R : CatalogRow A h) (P : Realization ℂ h) :
    Nonempty (GradedHilbert.UnitaryModel P.C) := by
  let x := (R.basis P).tensorData
  have e := (R.tensor_iff P (R.tensorModel x)).mpr (R.tensorInvariant_model x).symm
  exact e.symm.unitaryModel ⟨unitaryModel x.χ x.τ⟩

end CatLib.TambaraYamagami

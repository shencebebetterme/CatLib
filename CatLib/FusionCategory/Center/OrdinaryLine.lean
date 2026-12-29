/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:07:10 +08:00
-/
module

public import CatLib.FusionCategory.Center.TranslatedLine

/-! # Ordinary-sector twists and saturation

The equal entries on ordinary character lines and their translates give
a lower bound on the norm of the vector in `Modular.TranslatedRows`.
At equality the pairing with the vacuum is supported on those same lines.
This is the signed-row argument of S. Palcoux, hexagon 2611.00986v3,
Lemma 6.1 and §6.3, pp. 9–11.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter.NegativeCentralInvolution
open CategoryTheory MonoidalCategory InducedUnit CharacterProjector SphericalCharacter
open scoped Classical ComplexConjugate
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
attribute [local instance] FusionCategory.center
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 680000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    {p : PivotalStructure C} (hs : p.IsSpherical) (Z : NegativeCentralInvolution p)
local notation "R" => (GrothendieckRing C →+* ℂ)
local notation "L" => SimpleClass (Center C)
local notation "A" => centralClass p hs
local notation "r" => ribbonCenterOfSpherical ℂ p hs
local notation "S" => centerNormalizedS p (r)
local notation "t" => twistScalar ℂ (r)
local notation "J" => tensorSimplePerm Z.obj Z.square
local notation "q" => GrothendieckRing.of Z.obj.1

open Modular.TranslatedRows

variable [Fintype (SimpleClass (Center C))]
local notation "V" => vector (S) (t)
local notation "P" => pivotalCharacter p

private theorem ordinary_vector_mass (χ : R) {f a : ℝ} (hf : dualCodegree χ = 2 * f)
    (diag : χ (GrothendieckRing.of (A χ).rep.1) = a) :
    (∑ y, ‖V (A χ) (J (A χ)) y‖ ^ 2) = 4 + 8 * (a / (2*f)) := by
  have h := vector_mass (S) (t) (line_symm hs)
    (centerNormalizedS_unitary p hs (r) (centerBraidingTwist_induced p))
    (ribbonTwist_norm_one (r)) (centerNormalizedS_twistRelation p hs (r) (centerBraidingTwist_induced p))
    (line_apart hs Z χ χ) (line_twists hs Z χ).1
  have h1 : t (A χ) * S (A χ) (J (A χ)) * t (J (A χ)) = S (A χ) (A χ) := by
    rw [(line_twists hs Z χ).1,(line_twists hs Z χ).2,line_column hs Z,one_mul,
      mul_right_comm,← sq,Z.signValue_sq,one_mul]
  have h2 : t (J (A χ)) * S (J (A χ)) (J (A χ)) * t (J (A χ)) = S (A χ) (A χ) := by
    rw [(line_twists hs Z χ).2,line_both hs Z,← sq,Z.signValue_sq,one_mul,
      mul_right_comm,← sq,Z.signValue_sq,one_mul]
  rw [h h1 h2,scaled_real hs χ hf _ diag]
  rw [show (a:ℂ) / (2 * (f:ℂ)) = ((a / (2*f) : ℝ) : ℂ) by push_cast; rfl,Complex.ofReal_re]

private theorem ordinary_vector_entry (χ ψ : R) {f x : ℝ} (hf : dualCodegree χ = 2 * f)
    (ordinary : ψ q = 1) (entry : χ (GrothendieckRing.of (A ψ).rep.1) = x) :
    V (A χ) (J (A χ)) (A ψ) = ((2 * x / f : ℝ) : ℂ) ∧
    V (A χ) (J (A χ)) (J (A ψ)) = χ q * ((2 * x / f : ℝ) : ℂ) := by
  have ej : S (J (A χ)) (A ψ) = S (A χ) (A ψ) := by
    rw [line_symm hs (J (A χ)),line_column hs Z,ordinary,one_mul,line_symm hs (A ψ)]
  have real : conj (χ q) = χ q := by
    rcases sq_eq_one_iff.mp (Z.signValue_sq χ) with h|h <;> simp [h]
  constructor
  · rw [vector,ej,(line_twists hs Z ψ).1,scaled_real hs χ hf _ entry]
    simp only [map_add,map_div₀,map_mul,map_ofNat,Complex.conj_ofReal,Complex.ofReal_div,
      Complex.ofReal_mul,Complex.ofReal_ofNat]
    ring
  · rw [vector,line_column hs Z,line_both hs Z,(line_twists hs Z ψ).2,ordinary,
      scaled_real hs χ hf _ entry]
    simp only [map_add,map_div₀,map_mul,map_ofNat,Complex.conj_ofReal,Complex.ofReal_div,
      Complex.ofReal_mul,Complex.ofReal_ofNat,map_one,real]
    ring

private theorem vacuum_probe (χ : R) {f : ℝ} (hf : dualCodegree χ = 2 * f)
    (neg : χ q = -1) (ne : χ ≠ (P)) :
    (∑ y, V (A χ) (J (A χ)) y * S (A (P)) y) = (1:ℂ) / f := by
  have diff : A χ ≠ A (P) :=
    fun h => ne ((line p hs χ).unique (h.symm ▸ line p hs (P)))
  have sign : P q = -1 := by rw [pivotalCharacter_of,Z.dimension]
  rw [vector_probe (S) (t) (line_symm hs)
    (centerNormalizedS_unitary p hs (r) (centerBraidingTwist_induced p))
    (centerNormalizedS_twistRelation p hs (r) (centerBraidingTwist_induced p))
    diff (line_apart hs Z (P) χ).symm,
    (line_twists hs Z χ).1,(line_twists hs Z χ).2,(line_twists hs Z (P)).1,neg,
    line_symm hs (A χ),line_symm hs (J (A χ)),line_column hs Z,sign,pivotal_entry hs,hf]
  ring

variable {I : Type*} [Fintype I]

private theorem scaled_bound {n m f a : ℝ} (pos : 0 < f) :
    2 * (n * (2 * m / f) ^ 2) ≤ 4 + 8 * (a / (2 * f)) ↔
    2 * n * m ^ 2 ≤ f ^ 2 + f * a := by
  field_simp
  constructor <;> intro h <;> linarith

private theorem scaled_eq {n m f a : ℝ} (pos : 0 < f)
    (h : 2 * n * m ^ 2 = f ^ 2 + f * a) :
    2 * (n * (2 * m / f) ^ 2) = 4 + 8 * (a / (2 * f)) := by
  field_simp
  linarith

/-- A family of ordinary lines with constant real entry. At equality a
negative line different from the pivotal line determines the total vacuum
weight of the family. The codegrees here are those upstairs. -/
theorem ordinary_line_bound (χ : R)
    {f a m : ℝ} (pos : 0 < f) (hf : dualCodegree χ = 2 * f)
    (diag : χ (GrothendieckRing.of (A χ).rep.1) = a)
    (ψ : I ↪ R) (ordinary : ∀ i, ψ i q = 1)
    (entry : ∀ i, χ (GrothendieckRing.of (A (ψ i)).rep.1) = m) :
    2 * (Fintype.card I : ℝ) * m ^ 2 ≤ f ^ 2 + f * a ∧
    (2 * (Fintype.card I : ℝ) * m ^ 2 = f ^ 2 + f * a →
      χ q = -1 → χ ≠ (P) → 4 * m * (∑ i, (dualCodegree (ψ i))⁻¹) = (1 : ℂ)) := by
  let v := V (A χ) (J (A χ))
  let e := linePairs hs Z ψ
  have total := ordinary_vector_mass hs Z χ hf diag
  change (∑ y, ‖v y‖ ^ 2) = _ at total
  have left (i : I) : v (e (false,i)) = ((2 * m / f : ℝ) : ℂ) :=
    (ordinary_vector_entry hs Z χ _ hf (ordinary i) (entry i)).1
  have right (i : I) : v (e (true,i)) = χ q * ((2 * m / f : ℝ) : ℂ) :=
    (ordinary_vector_entry hs Z χ _ hf (ordinary i) (entry i)).2
  have partialMass := pair_weight v e (fun _ => 2 * m / f) (sign_norm Z χ) left right
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at partialMass
  obtain ⟨le,support⟩ := restriction v e
  rw [partialMass,total] at le support
  refine ⟨(scaled_bound pos).mp le,?_⟩
  intro exactMass neg ne
  have h := support (scaled_eq pos exactMass) ((S) (A (P)))
  have vac := vacuum_probe hs Z χ hf neg ne
  change (∑ y, v y * S (A (P)) y) = _ at vac
  have sign : P q = -1 := by rw [pivotalCharacter_of,Z.dimension]
  have u (i : I) : S (A (P)) (e (false,i)) = (dualCodegree (ψ i))⁻¹ :=
    pivotal_entry hs _
  have u' (i : I) : S (A (P)) (e (true,i)) = -(dualCodegree (ψ i))⁻¹ := by
    change S (A (P)) (J (A (ψ i))) = _
    rw [line_column hs Z,sign,neg_one_mul,pivotal_entry hs]
  rw [vac,Fintype.sum_prod_type,Fintype.sum_bool] at h
  simp only [left,right,neg,u,u',neg_one_mul,neg_mul_neg,← Finset.mul_sum,
    Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_ofNat] at h
  have nz : (f : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pos.ne'
  field_simp at h
  simp only [one_div] at h
  linear_combination -h

end CatLib.FusionCenter.NegativeCentralInvolution

module

public import CatLib.Modular.HopfLinkCharacters
public import CatLib.FusionCategory.Dimension.GaloisDimension

/-! # The cubic modular relation from Hopf-link characters and balancing -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory
open scoped ComplexConjugate
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory ℂ C] [BraidedCategory C]
  [Fintype (SimpleClass C)] (r : RibbonStructure C)
local notation "L" => SimpleClass C

/-- The simple dimensions and positive Gauss sum of a ribbon fusion category. -/
def ribbonSimpleDimension (i : L) : ℂ := ribbonTrace ℂ r i.rep (𝟙 i.rep)
def ribbonGaussSum : ℂ := ∑ i : L, twistScalar ℂ r i * ribbonSimpleDimension r i ^ 2

local notation "d" => ribbonSimpleDimension r
local notation "t" => twistScalar ℂ r
local notation "S" => r.sMatrix ℂ
local notation "g" => ribbonGaussSum r

omit [Fintype L] in
private theorem dim_eq_pivotal (i : L) :
    d i = pivotalDimension ℂ r.toBraidingTwist.toPivotal i.rep := by
  change quantumDimension ℂ (𝟙 _ ≫ _) = _
  rw [Category.id_comp]; rfl

theorem ribbonSimpleDimension_real (i : L) : conj (d i) = d i := by
  rw [dim_eq_pivotal]
  exact sphericalDimension_real _ r.isSpherical _

theorem ribbonSimpleDimension_dual (i : L) : d (fusionDualClass ℂ i) = d i := by
  rw [dim_eq_pivotal,dim_eq_pivotal,pivotalDimension_dual_conj,sphericalDimension_real _ r.isSpherical]

theorem ribbonTwist_norm_one (i : L) : ‖t i‖ = 1 := by
  obtain ⟨n,pos,eq⟩ := isOfFinOrder_iff_pow_eq_one.mp
    (twistScalar_isOfFinOrder ℂ r i (Vafa.simpleTwist_isOfFinOrder ℂ r i))
  exact Complex.norm_eq_one_of_pow_eq_one eq pos.ne'

omit [Fintype L] in
theorem ribbonTwist_dual (i : L) : t (fusionDualClass ℂ i) = t i :=
  congrArg (fun z : ℂˣ => (z : ℂ)) (Vafa.twistUnit_dual ℂ r i)

theorem hopfCharacter_product (i j k : L) :
    let χ := hopfLinkCharacter r i
    χ (GrothendieckRing.of j.rep) * χ (GrothendieckRing.of k.rep) =
      ∑ l : L, (fusionMultiplicity ℂ j.rep k.rep l.rep : ℂ) * χ (GrothendieckRing.of l.rep) := by
  intro χ
  rw [← map_mul, ← GrothendieckRing.of_tensor, GrothendieckRing.of_eq_sum_simples ℂ]
  simp [fusionMultiplicity,zsmul_eq_mul]

theorem sMatrix_dual_right (i j : L) : S i (fusionDualClass ℂ j) = conj (S i j) := by
  let χ := hopfLinkCharacter r i
  let v (k : L) := χ (GrothendieckRing.of k.rep)
  have unit : v (fusionUnitClass ℂ) = 1 := by
    dsimp only [v]; rw [GrothendieckRing.of_iso (fusionUnitClassRepIso ℂ),GrothendieckRing.of_unit,map_one]
  have dual := fusionCharacter_dual_conj v unit (hopfCharacter_product r i) j
  change χ (GrothendieckRing.of _) = conj (χ (GrothendieckRing.of _)) at dual
  dsimp only [χ] at dual
  rw [hopfLinkCharacter_simple,hopfLinkCharacter_simple,map_div₀] at dual
  change _ / d i = _ / conj (d i) at dual
  rw [ribbonSimpleDimension_real] at dual
  exact (div_left_inj' (ribbonDimension_ne_zero r i)).mp dual

theorem sMatrix_dual_left (i j : L) : S (fusionDualClass ℂ i) j = conj (S i j) := by
  rw [sMatrix_swap,sMatrix_dual_right,sMatrix_swap r j i]

theorem sMatrix_product (k i j : L) :
    S i k * S k j = ∑ l : L, (fusionMultiplicity ℂ i.rep j.rep l.rep : ℂ) * S l k * d k := by
  have h := hopfCharacter_product r k i j
  simp only [hopfLinkCharacter_simple] at h
  have eq := congrArg (· * (d k * d k)) h
  change (_ / d k * (_ / d k)) * _ = (∑ l : L, _ * (S k l / d k)) * _ at eq
  rw [Finset.sum_mul] at eq
  rw [sMatrix_swap r i k]
  convert eq using 1
  · field_simp [show d k ≠ 0 from ribbonDimension_ne_zero r k]
  · apply Finset.sum_congr rfl; intro l _
    rw [sMatrix_swap r l k]
    field_simp [show d k ≠ 0 from ribbonDimension_ne_zero r k]

theorem sMatrix_inverse_twist_dimension_sum (i : L) :
    (∑ j : L, S i j * (t j)⁻¹ * d j) = conj g * t i * d i := by
  have h := congrArg conj (sMatrix_twist_dimension_sum r (fusionDualClass ℂ i))
  change conj (t _ * ∑ j, S _ j * t j * d j) = conj (g * d _) at h
  simp only [ribbonTwist_dual,map_mul,map_sum,sMatrix_dual_left,ribbonSimpleDimension_dual,
    ribbonSimpleDimension_real,Complex.conj_conj] at h
  simp_rw [← Complex.inv_eq_conj (ribbonTwist_norm_one r _)] at h
  calc
    _ = t i * ((t i)⁻¹ * ∑ j, S i j * (t j)⁻¹ * d j) := by
      rw [← mul_assoc,mul_inv_cancel₀,one_mul]
      exact fun z => by have := ribbonTwist_norm_one r i; simp [z] at this
    _ = _ := by rw [h]; ring

/-- Entrywise cubic relation for the positive Hopf link and the inverse
ribbon twist. In the center the normalizing scalar is the positive global
dimension, by the Gauss-sum formula. -/
theorem sMatrix_inverseTwist_sMatrix (i j : L) :
    (∑ k : L, (S i k * (t k)⁻¹) * S k j) = conj g * (t i * S i j * t j) := by
  let n (l : L) := (fusionMultiplicity ℂ i.rep j.rep l.rep : ℂ)
  calc
    _ = ∑ k : L, (S i k * S k j) * (t k)⁻¹ :=
      Finset.sum_congr rfl fun k _ => by ring
    _ = ∑ k : L, ∑ l : L, n l * (S l k * (t k)⁻¹ * d k) := by
      apply Finset.sum_congr rfl; intro k _
      rw [sMatrix_product,Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ => by dsimp [n]; ring
    _ = ∑ l : L, n l * (conj g * t l * d l) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro l _
      rw [← Finset.mul_sum,sMatrix_inverse_twist_dimension_sum]
    _ = conj g * (∑ l, n l * t l * d l) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
    _ = _ := by
      rw [show (∑ l, n l * t l * d l) = t i * t j * S i j from (sMatrix_balancing_sum r i j).symm]
      ring

end CatLib.FusionCenter

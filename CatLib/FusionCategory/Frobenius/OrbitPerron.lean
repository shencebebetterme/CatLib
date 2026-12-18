/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 23:19:16 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FaithfulOrbit
public import CatLib.FusionCategory.Dimension.SphericalPerron

public import CatLib.FusionCategory.Sphericalization.PositivePivot

/-! # Perron dimensions on one orbit

A simultaneous subeigenvector at the Perron dimensions of the acting
subcategory is proportional to the ambient Perron vector on each orbit.
The dimension of the part of X ⊗ X* in the subcategory can therefore
be computed from the orbit mass.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open CategoryTheory MonoidalCategory FusionCenter BalancedCover IntrinsicSphericalization Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "B" => fusionBasedRingData (C := C) ℂ
local notation "d" => IntrinsicSphericalization.simpleDimension C

theorem unit_piece (n : ℕ) :
    piece C n (fusionUnitClass ℂ) = (B).upperCentralSeries n := by
  have e : (B).basis (fusionUnitClass ℂ) = 1 := fusionClassBasis_unit ℂ
  ext i
  constructor
  · rintro ⟨j,hj,occ⟩
    exact ((B).occurs_unit_right e j i).mp occ ▸ hj
  exact fun hi => ⟨i,hi,((B).occurs_unit_right e i i).mpr rfl⟩

namespace Perron

def f (i : I) := fusionFPDim ℂ i.rep
def N (a i j : I) : ℝ := fusionMultiplicity ℂ a.rep i.rep j.rep

theorem pos (i : I) : 0 < f i := fusionFPDim_simple_character.1 i

omit [Fintype (SimpleClass C)] in
theorem nonneg (a i j : I) : 0 ≤ N a i j := Nat.cast_nonneg _

theorem occurs (a i j : I) : (B).Occurs a i j ↔ N a i j ≠ 0 := by
  rw [PositiveBasis.Occurs,fusion_coeff_ne_zero_iff,N,Nat.cast_ne_zero,fusionMultiplicity,
      ← Nat.pos_iff_ne_zero,Module.finrank_pos_iff_exists_ne_zero]

theorem row (a i : I) : ∑ j, N a i j * f j = f a * f i :=
  (fusionFPDim_simple_character.2 a i).symm

theorem dual (a i j : I) : N (fusionDualClass ℂ a) j i = N a i j := by
  rw [N,N,← signMultiplicity_add,← signMultiplicity_add,sign_reciprocity,sign_reciprocity]

theorem f_dual (a : I) : f (fusionDualClass ℂ a) = f a := by
  simp only [f,fusionFPDim_eq_basedRing,fusionObjectClass_rep]
  exact (B).fpDim_dual a

theorem col (a j : I) : ∑ i, N a i j * f i = f a * f j := by
  simpa only [dual,f_dual] using row (fusionDualClass ℂ a) j

theorem assoc (a b i j : I) :
    ∑ k, N a b k * N k i j = ∑ k, N b i k * N a k j := by
  have h := congrArg (fun M : Matrix I I ℕ => M j i) (fusionMatrix_mul_eq_sum ℂ a.rep b.rep)
  simp only [Matrix.sum_apply,Matrix.smul_apply,Matrix.mul_apply] at h
  simp only [nsmul_eq_mul] at h
  have eq : ∑ k : I, fusionMultiplicity ℂ a.rep b.rep k.rep * fusionMultiplicity ℂ k.rep i.rep j.rep =
      ∑ k : I, fusionMultiplicity ℂ b.rep i.rep k.rep * fusionMultiplicity ℂ a.rep k.rep j.rep :=
    h.symm.trans (sum_congr rfl fun _ _ => Nat.mul_comm _ _)
  unfold N
  exact_mod_cast eq

variable {S : Set (SimpleClass C)} (cl : (fusionBasedRingData (C := C) ℂ).IsClosedSupport S)
include cl

theorem proportional (v : I → ℝ)
    (sub : ∀ a ∈ S, ∀ i : I, f a * v i ≤ ∑ j, N a i j * v j) (x : I) :
    ∃ c : ℝ, ∀ j ∈ orbit (B) S x, v j = c * f j := by
  let U := univ.filter (· ∈ orbit (B) S x)
  have hx := self_mem (B) (fusionBasedRingData_isFusion ℂ).2 cl x
  obtain ⟨i,hi,maximum⟩ := exists_max_image U (fun j => v j / f j)
    ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
  let c := v i / f i
  have vi : c * f i = v i := div_mul_cancel₀ _ (pos i).ne'
  have eq := orbit_eq (B) cl (mem_filter.mp hi).2
  refine ⟨c,fun j hj => ?_⟩
  have le (k) (hk : k ∈ orbit (B) S x) : v k ≤ c * f k :=
    (div_le_iff₀ (pos k)).mp (maximum k (mem_filter.mpr ⟨mem_univ _,hk⟩))
  by_contra ne
  obtain ⟨a,ha,r⟩ := (show j ∈ orbit (B) S i by rwa [eq])
  have bad : (∑ k, N a i k * v k) < ∑ k, N a i k * (c * f k) := by
    refine sum_lt_sum (fun k _ => ?_) ⟨j,mem_univ _,mul_lt_mul_of_pos_left
      ((le j hj).lt_of_ne ne) ((nonneg a i j).lt_of_ne ((occurs a i j).mp r).symm)⟩
    by_cases h : N a i k = 0
    · simp [h]
    exact mul_le_mul_of_nonneg_left (le k (by rw [← eq]; exact ⟨a,ha,(occurs a i k).mpr h⟩)) (nonneg ..)
  simp_rw [mul_left_comm (N a i _) c] at bad
  rw [← mul_sum,row,mul_left_comm c,vi] at bad
  exact bad.not_ge (sub a ha i)

def partialDimension (S : Set I) (x i : I) : ℝ :=
  ∑ b ∈ univ.filter (· ∈ S), f b * N b x i

theorem partial_eigen (x : I) (a : I) (ha : a ∈ S) (i : I) :
    ∑ j, N a i j * partialDimension S x j = f a * partialDimension S x i := by
  let T := univ.filter (· ∈ S)
  let u := fusionDualClass ℂ a
  have hu : u ∈ S := cl.dual ha
  have inner (k : I) : ∑ b ∈ T, N u b k * f b = if k ∈ S then f a * f k else 0 := by
    by_cases hk : k ∈ S
    · rw [ite_eq_left hk,← f_dual a,← col]
      apply sum_subset (subset_univ _)
      intro b _ hb
      have h : N u b k = 0 := by
        by_contra nz
        have mem := cl.mul (cl.dual hu) hk (((B).occurs_left_dual u b k).mp ((occurs u b k).mpr nz))
        exact hb (mem_filter.mpr ⟨mem_univ _,mem⟩)
      rw [h,zero_mul]
    rw [ite_eq_right hk]
    apply sum_eq_zero
    intro b hb
    have h : N u b k = 0 := by
      by_contra nz
      exact hk (cl.mul hu (mem_filter.mp hb).2 ((occurs u b k).mpr nz))
    rw [h,zero_mul]
  calc
    _ = ∑ b ∈ T, f b * ∑ j, N b x j * N u j i := by
      simp only [partialDimension,mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun b _ => sum_congr rfl fun j _ => by dsimp [u]; rw [dual]; ring
    _ = ∑ k, (∑ b ∈ T, N u b k * f b) * N k x i := by
      simp only [← assoc,mul_sum,sum_mul]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ = _ := by
      simp only [inner,partialDimension,sum_filter,mul_sum,ite_mul,mul_ite,zero_mul,mul_zero,mul_assoc]

theorem partial_mass (x : I) :
    partialDimension S x x * mass f (orbit (B) S x) = mass f S * f x ^ 2 := by
  let U := univ.filter (· ∈ orbit (B) S x)
  let T := univ.filter (· ∈ S)
  obtain ⟨c,prop⟩ := proportional cl (partialDimension S x)
    (fun a ha i => (partial_eigen cl x a ha i).ge) x
  have sumEq : c * mass f (orbit (B) S x) = mass f S * f x := by
    calc
      _ = ∑ j ∈ U, partialDimension S x j * f j := by
        rw [mass,mul_sum]
        exact sum_congr rfl fun j hj => by rw [prop j (mem_filter.mp hj).2,sq,mul_assoc]
      _ = ∑ j, partialDimension S x j * f j := by
        apply sum_subset (subset_univ _)
        intro j _ hj
        suffices h : partialDimension S x j = 0 by rw [h,zero_mul]
        refine sum_eq_zero fun b hb => ?_
        have z : N b x j = 0 := by
          by_contra nz
          exact hj (mem_filter.mpr ⟨mem_univ _,⟨b,(mem_filter.mp hb).2,(occurs _ _ _).mpr nz⟩⟩)
        rw [z,mul_zero]
      _ = _ := by
        simp only [partialDimension,mass,sum_mul,mul_assoc]
        rw [sum_comm]
        exact sum_congr rfl fun b _ => by rw [← mul_sum,row,sq,mul_assoc]
  rw [prop x (self_mem (B) (fusionBasedRingData_isFusion ℂ).2 cl x),mul_right_comm,sumEq,sq,mul_assoc]


omit cl in
theorem mapped_square (σ : ℂ ≃+* ℂ) (i : I) :
    σ (d i ^ 2) = (‖σ (d i)‖ : ℂ) ^ 2 := by
  obtain ⟨t,ht,h⟩ := squaredNorm_conjugate_positive (simpleDoubleDualIso ℂ) σ.toRatAlgEquiv i
  rw [norm_eq C] at h
  change σ (d i ^ 2) = t at h
  rw [h,← Complex.ofReal_pow,← norm_pow,← map_pow,h,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]

/-- A positive conjugate is only needed on the acting subcategory. -/
theorem orbit_scale (σ : ℂ ≃+* ℂ) (e : ∀ a ∈ S, σ (d a ^ 2) = (f a : ℂ) ^ 2) (x : I) :
    ∃ c : ℂ, ∀ i ∈ orbit (B) S x, σ (d i ^ 2) = c * (f i : ℂ) ^ 2 := by
  have sub (a : I) (ha : a ∈ S) (i : I) :
      f a * ‖σ (d i)‖ ≤ ∑ j, N a i j * ‖σ (d j)‖ := by
    have eq : ‖σ (d a)‖ = f a := by
      have h := (mapped_square σ a).symm.trans (e a ha)
      rw [← Complex.ofReal_pow,← Complex.ofReal_pow,Complex.ofReal_inj] at h
      exact (sq_eq_sq₀ (norm_nonneg _) (pos a).le).mp h
    rw [← eq,← norm_mul,← map_mul,simpleDimension_product,map_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
    rw [map_mul,map_intCast,norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [Complex.norm_intCast]
    unfold N
    exact_mod_cast (BalancedCover.signedCoefficient_bounds C a i j).1
  obtain ⟨c,h⟩ := proportional cl (fun i => ‖σ (d i)‖) sub x
  exact ⟨(c : ℂ)^2,fun i hi => by rw [mapped_square,h i hi,Complex.ofReal_mul,mul_pow]⟩

omit cl in
theorem mapped_mass (S : Set I) (σ : ℂ ≃+* ℂ) (c : ℂ)
    (e : ∀ a ∈ S, σ (d a ^ 2) = c * (f a : ℂ) ^ 2) :
    σ (mass d S) = c * ((mass f S : ℝ) : ℂ) := by
  rw [mass,mass,map_sum,Complex.ofReal_sum,mul_sum]
  exact sum_congr rfl fun i hi => by rw [e i (mem_filter.mp hi).2,Complex.ofReal_pow]

omit cl in
/-- Test divisibility using the internal endomorphism FP dimension of one
simple. No positivity or pivotal structure is required on the ambient category. -/
theorem of_partial_dimension (n : ℕ) (σ : ℂ ≃+* ℂ)
    (e : ∀ a ∈ (B).upperCentralSeries n, σ (d a ^ 2) = (f a : ℂ) ^ 2)
    (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep) (x : I)
    (div : IsIntegral ℤ (mass f ((B).upperCentralSeries n) ^ 2 /
      partialDimension ((B).upperCentralSeries n) x x)) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x)) := by
  apply of_two_orbits (n := n) s x
  rw [norm_eq C,weight,unit_piece,weight,piece]
  let T := (B).upperCentralSeries n
  let U := orbit (B) T x
  have cl := closed_stage (B) n
  obtain ⟨c,h⟩ := orbit_scale cl σ e x
  have hx := self_mem (B) (fusionBasedRingData_isFusion ℂ).2 cl x
  have aux : σ (mass d T * mass d U / d x ^ 2) =
      ((mass f T ^ 2 / partialDimension T x x : ℝ) : ℂ) := by
    have nz := (map_ne_zero σ).mpr (pow_ne_zero 2 ((signed_weights C).nonzero x))
    have ne : (partialDimension T x x : ℂ) ≠ 0 := by
      rw [Complex.ofReal_ne_zero]
      intro z
      have nz' : 0 < mass f T := sum_pos (fun i _ => sq_pos_of_pos (pos i))
        ⟨fusionUnitClass ℂ,mem_filter.mpr ⟨mem_univ _,cl.unit
          (by rw [← show (B).basis (fusionUnitClass ℂ) = 1 from fusionClassBasis_unit ℂ]; simp)⟩⟩
      exact (mul_pos nz' (sq_pos_of_pos (pos x))).ne' (by rw [← partial_mass cl x,z,zero_mul])
    rw [map_div₀,Complex.ofReal_div,div_eq_div_iff nz ne,map_mul,
      mapped_mass T σ 1 (fun a ha => by rw [one_mul,e a ha]),mapped_mass U σ c h,h x hx]
    have id : (partialDimension T x x : ℂ) * ((mass f U : ℝ) : ℂ) =
        ((mass f T : ℝ) : ℂ) * (f x : ℂ) ^ 2 := by exact_mod_cast partial_mass cl x
    rw [Complex.ofReal_pow]
    linear_combination c * ((mass f T : ℝ) : ℂ) * id
  rw [← σ.symm_apply_apply (mass d T * mass d U / d x ^ 2),aux]
  exact (div.map Complex.ofRealHom.toIntAlgHom).map σ.symm.toRingHom.toIntAlgHom

end Perron
end CatLib.Frobenius.Tower

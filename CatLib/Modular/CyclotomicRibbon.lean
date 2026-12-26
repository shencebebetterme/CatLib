/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 18:30:10 +08:00
-/
module

public import CatLib.Modular.ProjectiveCongruenceOver
public import CatLib.Modular.ReindexProjective
public import CatLib.Modular.IntegerGaussSumOver
public import Canon.FieldTheory.MaxCyclotomic
import CatLib.QuantumTopology.ModularMatrices
import Canon.TensorCat.ModularGroupRep.Proofs
import Canon.TensorCat.TwistGaussSum.Proofs

/-! # Cyclotomic modular data over the ground field (R568–569)

The balancing formula puts every Hopf-link entry in the cyclotomic
subfield already in the premodular case. Given an embedding of just this
subfield into the complex numbers, the normalized matrices determine a
unique projective action.
-/

public section
namespace CatLib.FusionCenter
open CategoryTheory Matrix
open scoped Classical MatrixGroups ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k] {C : Type*} [Category* C]
    [FusionCategory k C] [BraidedCategory C] [Fintype (SimpleClass C)] (r : RibbonStructure C)
local notation "I" => SimpleClass C
local notation "t" => twistScalar k r
local notation "d" => ribbonSimpleDimensionOver k r
local notation "K" => maxCyclotomic k

omit [CharZero k] in
theorem twistScalar_cyclotomic (i : I) : t i ∈ K :=
  maxCyclotomic.mem_of_isOfFinOrder
    (twistScalar_isOfFinOrder k r i (Vafa.simpleTwist_isOfFinOrder k r i))

omit [Fintype (SimpleClass C)] in
theorem ribbonDimension_cyclotomic (i : I) : d i ∈ K := by
  let := BraidedFusionCategory.ofExisting k C
  rw [← QuantumTopology.dimension]
  exact (QuantumTopology.premodular k r).ribbonScalarDim_mem_maxCyclotomic k _

omit [Fintype (SimpleClass C)] in
theorem cyclotomicConj_ribbonDimension (i : I) {z : K} (hz : (z : k) = d i) :
    cyclotomicConj k z = z := by
  let := BraidedFusionCategory.ofExisting k C
  exact (QuantumTopology.premodular k r).cyclotomicConj_ribbonScalarDim k
    (QuantumTopology.labels C i) (hz.trans (QuantumTopology.dimension k r i).symm)

/-- No modularity or matrix inversion is required for cyclotomicity of S. -/
theorem sMatrix_mem_maxCyclotomic (i j : I) : r.sMatrix k i j ∈ K := by
  have h : t i * t j * r.sMatrix k i j ∈ K := by
    rw [sMatrix_balancing_sum_over k r i j]
    apply Subfield.sum_mem
    intro l _
    rw [ribbonTrace_id_eq_ribbonSimpleDimensionOver]
    exact (K).mul_mem ((K).mul_mem (natCast_mem K _) (twistScalar_cyclotomic k r l))
      (ribbonDimension_cyclotomic k r l)
  have u : t i * t j ≠ 0 := mul_ne_zero (Vafa.twistUnit k r i).ne_zero (Vafa.twistUnit k r j).ne_zero
  rw [← mul_div_cancel_left₀ (r.sMatrix k i j) u]
  exact (K).div_mem h
    ((K).mul_mem (twistScalar_cyclotomic k r i) (twistScalar_cyclotomic k r j))

theorem integerGaussSumOver_cyclotomic (n : ℤ) : integerGaussSumOver k r n ∈ K :=
  integerGaussSumOver_mem k r K (twistScalar_cyclotomic k r)
    (fun i => (K).pow_mem (ribbonDimension_cyclotomic k r i) 2) n

/-- Cyclotomic conjugation changes the sign of any integer index. -/
theorem cyclotomicConj_integerGaussSumOver (n : ℤ) {z : K}
    (hz : (z : k) = integerGaussSumOver k r n) :
    (cyclotomicConj k z : k) = integerGaussSumOver k r (-n) := by
  let a (i : I) : K := ⟨d i, ribbonDimension_cyclotomic k r i⟩
  let b (i : I) : K := ⟨t i, twistScalar_cyclotomic k r i⟩
  have h : z = ∑ i, a i ^ 2 * b i ^ n := by
    apply Subtype.ext
    rw [hz, integerGaussSumOver]
    push_cast
    rfl
  have hd (i) : cyclotomicConj k (a i) = a i := cyclotomicConj_ribbonDimension k r i rfl
  have ht (i) : cyclotomicConj k (b i) = (b i)⁻¹ := by
    have he := twistScalar_isOfFinOrder k r i (Vafa.simpleTwist_isOfFinOrder k r i)
    exact cyclotomicConj.apply_eq_inv he.orderOf_pos.ne' (Subtype.ext (pow_orderOf_eq_one (t i)))
  rw [h, map_sum, integerGaussSumOver]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow, map_zpow₀, hd, ht, _root_.inv_zpow, _root_.zpow_neg]
  rfl

/-- Compatibility with complex conjugation under every complex embedding.
The embedding only needs to be defined on the cyclotomic subfield. -/
theorem map_integerGaussSumOver_neg (ι : (K) →+* ℂ) (n : ℤ) :
    ι ⟨integerGaussSumOver k r (-n), integerGaussSumOver_cyclotomic k r (-n)⟩ =
      conj (ι ⟨integerGaussSumOver k r n, integerGaussSumOver_cyclotomic k r n⟩) := by
  let z : K := ⟨integerGaussSumOver k r n, integerGaussSumOver_cyclotomic k r n⟩
  have h : cyclotomicConj k z =
      ⟨integerGaussSumOver k r (-n), integerGaussSumOver_cyclotomic k r (-n)⟩ :=
    Subtype.ext (cyclotomicConj_integerGaussSumOver k r n rfl)
  rw [← h]
  exact RootsOfUnityClosure.map_apply_eq_conj (k := k) (cyclotomicConj k).toRingHom
    (fun ζ ⟨m,hm,hζ⟩ => cyclotomicConj.apply_eq_inv hm hζ) ι z

/-- Both signs are cyclotomic and are exchanged by cyclotomic conjugation,
even when the category is degenerate. -/
theorem gaussSums_cyclotomic :
    positiveGaussSum k r ∈ K ∧ negativeGaussSum k r ∈ K ∧
      ∀ z : K, (z : k) = positiveGaussSum k r → (cyclotomicConj k z : k) = negativeGaussSum k r := by
  let := BraidedFusionCategory.ofExisting k C
  have p := QuantumTopology.premodular k r
  rw [← QuantumTopology.gaussSum_one, ← QuantumTopology.gaussSum_neg_one]
  exact ⟨p.gaussSum_mem_maxCyclotomic k 1, p.gaussSum_mem_maxCyclotomic k (-1),
    fun _ h => p.cyclotomicConj_gaussSum k 1 h⟩

theorem gaussSum_ratio_torsion (hm : r.IsModular k) :
    IsOfFinOrder (positiveGaussSum k r / negativeGaussSum k r) := by
  let := BraidedFusionCategory.ofExisting k C
  rw [← QuantumTopology.gaussSum_one, ← QuantumTopology.gaussSum_neg_one]
  exact ((QuantumTopology.modularCriterion k r).mpr hm).isOfFinOrder_gaussSum_div_gaussSum k

/-- Complex realization after any embedding of the cyclotomic subfield.
The unique representation has the normalized Hopf link and the inverse
twists as its projective generators. -/
theorem exists_cyclotomic_projective_representation (hm : r.IsModular k) (ι : K →+* ℂ) :
    ∃ (S₀ T₀ : Matrix I I K) (D₀ : K) (z : ℝ),
      S₀.map (K).subtype = r.sMatrix k ∧
      T₀.map (K).subtype = diagonal (fun i : I => (t i)⁻¹) ∧
      (D₀ : k) = ∑ i : I, d i ^ 2 ∧ 0 < z ∧ (z : ℂ) ^ 2 = ι D₀ ∧
      ∃ A B : GL I ℂ, A.val = (z : ℂ)⁻¹ • S₀.map ι ∧ B.val = T₀.map ι ∧
        ∃! ρ : SL(2, ℤ) →* PGL(I,ℂ),
          ρ ModularGroup.S = ProjGenLinGroup.mk A ∧ ρ ModularGroup.T = ProjGenLinGroup.mk B := by
  let := BraidedFusionCategory.ofExisting k C
  let e := QuantumTopology.labels C
  let := Fintype.ofEquiv _ e
  obtain ⟨s, b, D, z, hs, hb, hd, hz, he, A, B, ha, hc, ρ, ⟨hS,hT⟩, _⟩ :=
    (TensorCat.modular_projective_representation_proved r.θ
      ((QuantumTopology.modularCriterion k r).mpr hm)).2.2 ι
  refine ⟨s.submatrix e e, b.submatrix e e, D, z, ?_, ?_,
    hd.trans (QuantumTopology.premodularDim k r), hz, he, reindexGL ℂ e.symm A,
    reindexGL ℂ e.symm B, ?_, ?_, (reindexPGL ℂ e.symm).toMonoidHom.comp ρ, ⟨?_, ?_⟩, ?_⟩
  · change (s.map (K).subtype).submatrix e e = _
    rw [hs]
    exact QuantumTopology.matrixS k r
  · change (b.map (K).subtype).submatrix e e = _
    rw [hb]
    exact QuantumTopology.matrixT k r
  · rw [reindexGL_val,ha]; rfl
  · rw [reindexGL_val,hc]; rfl
  · rw [MonoidHom.comp_apply, hS]; rfl
  · rw [MonoidHom.comp_apply, hT]; rfl
  · rintro ψ ⟨a,b'⟩
    apply MonoidHom.eq_of_eqOn_dense SpecialLinearGroup.SL2Z_generators
    rintro g (rfl|hg)
    · rw [a, MonoidHom.comp_apply, hS]; rfl
    · obtain rfl := Set.mem_singleton_iff.mp hg
      rw [b', MonoidHom.comp_apply, hT]; rfl

end CatLib.FusionCenter

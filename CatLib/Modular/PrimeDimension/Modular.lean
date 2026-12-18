/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 02:15:25 +08:00
-/
module

public import CatLib.Modular.PrimeDimension.Fixed
public import CatLib.Modular.LinearGalois
public import CatLib.Modular.HigherGaussGalois
public import CatLib.FusionCategory.Center.BraidedPairLevel
public import CatLib.FusionCategory.Finiteness.RankArithmetic
public import CatLib.FusionCategory.Grading.PrimePowerComplex
public import CatLib.NumberTheory.CodegreeNorm

/-! # Prime global dimension in complex modular categories -/

@[expose] public section
noncomputable section
namespace CatLib.Codegree
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
attribute [local instance] centerRigid
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    [Fintype (SimpleClass C)] (r : RibbonStructure C) (hm : r.IsModular ℂ)
local notation "L" => SimpleClass C
local notation "Sm" => r.sMatrix ℂ
local notation "d" => ribbonSimpleDimension r
local notation "D" => ∑ i : L, d i ^ 2
local notation "t" => twistScalar ℂ r
local notation "u" => fusionUnitClass (C := C) ℂ
variable {p : ℕ} (hp : p.Prime) (dim : (∑ i : SimpleClass C, ribbonSimpleDimension r i ^ 2) = (p:ℂ))

include dim in
theorem prime_total : ∑ i : L, ‖d i‖^2 = (p:ℝ) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_natCast,← dim]
  exact Finset.sum_congr rfl fun i _ => ribbonDimension_norm_sq r i

include hm hp dim

theorem prime_period : ∃ n : ℕ, ∀ i, t i ^ (p^n) = 1 := by
  let := fusionCategory_center ℂ C
  let : Finite (SimpleClass (Center C)) := FiniteAbelianCategory.finite_simples (k := ℂ)
  let := Fintype.ofFinite (SimpleClass (Center C))
  let P := r.toBraidingTwist.toPivotal
  have hs := r.isSpherical
  have lev : frobeniusSchurExponent P hs = ribbonTwistLevel r :=
    braidedPairTwistLevel r P (fun _ => rfl) (hopfLinkCharacter_injective_of_isModular r hm)
      (ribbonCenterOfSpherical ℂ P hs) (centerBraidingTwist_induced P) hs
  have unique {q : ℕ} (hq : q.Prime) (h : q ∣ ribbonTwistLevel r) : q = p := by
    let := Fact.mk hq
    let R := integralClosure ℤ ℂ
    let J := Ideal.span ({(q : ℤ)} : Set ℤ)
    let : J.IsPrime := (Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hq.ne_zero)).mpr (Nat.prime_iff_prime_int.mp hq)
    obtain ⟨Q,hQ,e⟩ := J.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := R)
      (by
        intro z hz
        have a : z = 0 := FaithfulSMul.algebraMap_injective ℤ R
          ((RingHom.mem_ker.mp hz).trans (map_zero _).symm)
        exact a ▸ J.zero_mem)
    have val : sphericalDimensionInteger P = (p : R) := by
      apply Subtype.ext
      change (∑ i : L, d i ^ 2) = ((p:R):ℂ)
      simpa using dim
    have m : (q:ℤ) ∈ J := Ideal.subset_span (Set.mem_singleton _)
    rw [← e,Ideal.mem_comap,map_natCast] at m
    obtain ⟨b,hb⟩ : q ∣ frobeniusSchurExponent P hs := lev.symm ▸ h
    have mem := (categoricalCauchy P hs Q).mpr (by
      rw [hb,Nat.cast_mul];exact Ideal.mul_mem_right _ _ m)
    rw [val] at mem
    have m : (p:ℤ) ∈ J := by rw [← e,Ideal.mem_comap,map_natCast];exact mem
    rw [Ideal.mem_span_singleton] at m
    exact (Nat.prime_dvd_prime_iff_eq hq hp).mp (by exact_mod_cast m)
  have e := Nat.eq_prime_pow_of_unique_prime_dvd (ribbonTwistLevel_pos r).ne' unique
  exact ⟨_,(ribbonTwistLevel_dvd_iff r _).mp e.dvd⟩

theorem prime_data :
    ∃ A : PrimeData (SimpleClass C) p, A.u = u ∧ (∀ i, A.w i = ‖d i‖^2) ∧
      ∀ (σ : ℂ ≃ₐ[ℚ] ℂ) i j, σ (Sm i j / d i) = Sm (A.perm σ i) j / d (A.perm σ i) := by
  choose π hπ _ using fun σ : ℂ ≃ₐ[ℚ] ℂ => ribbon_galois_twist_ratios r hm σ.toRingEquiv
  obtain ⟨γ,root⟩ := IsAlgClosed.exists_pow_nat_eq (multiplicativeCentralCharge r)
    (by decide : 0 < (3:ℕ))
  refine ⟨⟨hp,u,fun i => ‖d i‖^2,t,γ,?_,twistScalar_vacuum_over ℂ r,?_,?_,
    prime_total r dim,prime_period r hm hp dim,?_,?_,π,?_,?_⟩,rfl,fun _ => rfl,hπ⟩
  · rw [ribbonDimension_vacuum,norm_one,one_pow]
  · exact fun i => pow_pos (norm_pos_iff.mpr (ribbonSimpleDimension_ne_zero r i)) _
  · intro i
    rw [ribbonDimension_norm_sq]
    exact (pivotalDimension_isIntegral ℂ _ _).pow 2
  · exact IsOfFinOrder.of_pow (root.symm ▸ centralCharge_torsion r hm)
      (by decide : (3:ℕ) ≠ 0)
  · have g : (‖ribbonGaussSum r‖:ℂ)^2 = p := by
      rw [← Complex.ofReal_pow,← Complex.normSq_eq_norm_sq,← Complex.mul_conj,
        gaussSum_mul_conj r hm,dim]
    have ag : (∑ i, ((‖d i‖^2:ℝ):ℂ)*t i) = ribbonGaussSum r :=
      Finset.sum_congr rfl fun i _ => by rw [ribbonDimension_norm_sq,mul_comm]
    rw [ag,show 6=3*2 by decide,pow_mul,root,multiplicativeCentralCharge,div_pow,g,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hp.ne_zero)]
  · intro σ i
    have a := galois_normalized_weight r hm σ.toRingEquiv (π σ) (hπ σ) i
    rw [dim,map_div₀,map_natCast,div_left_inj' (Nat.cast_ne_zero.mpr hp.ne_zero)] at a
    rw [ribbonDimension_norm_sq,ribbonDimension_norm_sq]
    exact a
  · exact fun σ => ribbon_galois_normalized_twists r hm root σ.toRingEquiv (π σ) (hπ σ)

theorem prime_pointed_of_fixed (fix : ∀ (σ : ℂ ≃ₐ[ℚ] ℂ) i, σ (d i) = d i) :
    IsPointedTensorCategory (C := C) := by
  obtain ⟨i,hi⟩ := exists_modularWeight_inv_eq_globalFPDim r hm
  obtain ⟨z,hz⟩ := integer_of_fixed_complex (z := d i) (pivotalDimension_isIntegral ℂ _ _)
    (fun σ => fix σ i)
  have nz : z ≠ 0 := fun e => ribbonSimpleDimension_ne_zero r i (by rw [← hz,e,Int.cast_zero])
  have int := modular_codegree_isIntegral r hm i
  rw [prime_total r dim,Complex.ofReal_div,Complex.ofReal_natCast,
    ribbonDimension_norm_sq,← hz] at int
  have dv : z*z ∣ (p:ℤ) := dvd_of_integral_div (mul_ne_zero nz nz)
    (by rw [Int.cast_natCast,Int.cast_mul,← sq];exact int)
  have un := (Nat.prime_iff_prime_int.mp hp).squarefree z dv
  apply FusionGrading.pointed_of_prime_globalFPDim hp
  rw [← hi,modularWeight,prime_total r dim,← hz]
  rcases Int.isUnit_iff.mp un with e|e <;> simp [e]

theorem prime_modular_large (large : 5 ≤ p) :
    IsPointedTensorCategory (C := C) ∨
    (p = 5 ∧ Fintype.card (SimpleClass C) = 4 ∧
      (Finset.univ.filter fun i : L => ‖d i‖^2 = 1).card = 2) := by
  let : Fact (5 ≤ p) := ⟨large⟩
  obtain ⟨A,au,aw,move⟩ := prime_data r hm hp dim
  by_cases h : A.normalized A.u = 1
  · left
    apply prime_pointed_of_fixed r hm hp dim
    intro σ i
    have e := move σ A.u i
    rw [A.fixed h,au,ribbonDimension_vacuum,div_one,sMatrix_vacuum_over] at e
    exact e
  obtain ⟨a,b,c⟩ := A.shifted h
  have rank := A.split
  rw [b,c] at rank
  refine .inr ⟨a,rank.symm,?_⟩
  simpa only [PrimeData.ones,aw] using b

theorem prime_modular_small (small : p < 5) : IsPointedTensorCategory (C := C) := by
  obtain ⟨A,_,aw,_⟩ := prime_data r hm hp dim
  have all (i : L) : ‖d i‖^2 = 1 := by
    rw [← aw]
    by_contra ne
    have g := A.gap ⟨i,(A.mem_other i).mpr ne⟩
    have a := Finset.card_pos.mpr (show A.ones.Nonempty from
      ⟨_,(A.mem_ones _).mpr A.u_weight⟩)
    have b := Finset.card_pos.mpr (show A.other.Nonempty from ⟨i,(A.mem_other i).mpr ne⟩)
    have h : p = 3 := by
      have : p ≠ 4 := by rintro rfl; norm_num at hp
      omega
    have e : A.other = {i} := (Finset.eq_singleton_iff_unique_mem.mpr
      ⟨(A.mem_other i).mpr ne,fun j hj => Finset.card_le_one.mp (show A.other.card ≤ 1 by omega)
        j hj i ((A.mem_other i).mpr ne)⟩)
    have m := A.mass
    rw [e,Finset.sum_singleton,show A.ones.card = 1 by omega,aw,h] at m
    norm_num at m
    have w : ‖d i‖^2 = 2 := by linarith
    have int := modular_codegree_isIntegral r hm i
    rw [prime_total r dim,w,h] at int
    have bad : (2:ℤ) ∣ 3 := dvd_of_integral_div (by decide) (by simpa using int)
    exact (by decide : ¬ (2:ℤ) ∣ 3) bad
  obtain ⟨i,hi⟩ := exists_modularWeight_inv_eq_globalFPDim r hm
  apply FusionGrading.pointed_of_prime_globalFPDim hp
  rw [← hi,modularWeight,prime_total r dim,all,one_div,inv_inv]

theorem prime_modular :
    IsPointedTensorCategory (C := C) ∨
    (p = 5 ∧ Fintype.card (SimpleClass C) = 4 ∧
      (Finset.univ.filter fun i : L => ‖d i‖^2 = 1).card = 2) :=
  (lt_or_ge p 5).elim (fun h => .inl (prime_modular_small r hm hp dim h))
    (prime_modular_large r hm hp dim)

end CatLib.Codegree

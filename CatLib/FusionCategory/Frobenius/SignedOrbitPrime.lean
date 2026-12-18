/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 01:17:10 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SurvivingProducts
public import CatLib.FusionCategory.Frobenius.CrossOrbit

/-! # A common prime for the surviving coordinates of the signed matrices

The finite quotient selects the very same support for the edge and
projector tests and for all the indexed minors. A multiplier t from a
certificate puts t D² in the square of the kernel. Cancellation gives
t D in the kernel, so the characteristic prime of the socle divides t.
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

local notation "k" => orbitIndex (B)
namespace SignedElimination
open scoped NumberField
open Residue
local notation "K" => Residue.field (d)
local notation "u" => Residue.lift (d) (dim_integral C)

theorem Row.killed {s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep}
    {V : Set I} {Q : Submodule ℤ ℂ} (q : ReductionKernel s V Q)
    (scaled : ∀ x ∉ V, ∀ y (m : ℤ), IsIntegral ℤ ((m : ℂ) * (d y / d x)) → (m : ℂ) * d y ∈ Q)
    (stable : ∀ r t, (∃ c : ℂ, IsIntegral ℤ c ∧ evaluate C t = c * evaluate C r) →
      evaluate C r ∈ Q → evaluate C t ∈ Q)
    (cancel : ∀ r w t, Factors r w t → evaluate C r ∈ Q → evaluate C w ∈ Q → evaluate C t ∈ Q)
    {r : I → ℤ} (h : Row V r) : evaluate C r ∈ Q := by
  induction h with
  | compress x _ hf supp ih => exact stable _ _ (Cross.evaluate_compress hf x supp) ih
  | cancel _ _ fac a b => exact cancel _ _ _ fac a b
  | pair hx ne o ha mix clear =>
    rw [map_smul,evaluate_single,zsmul_eq_mul]
    obtain ⟨b,hb⟩ := clear
    have rel := (two_label_equation ne o ha).2
    rw [← Int.cast_sub] at rel
    exact scaled _ hx _ _ (two_label_scaled_integral mix rel hb)
  | base h => exact q.relation h
  | trace S y =>
    rw [map_sub,evaluate_projectedTrace,evaluate_subcategory,sub_self]
    exact Q.zero_mem
  | add _ _ a b => rw [map_add]; exact Q.add_mem a b
  | smul m _ a => rw [map_smul]; exact Q.smul_mem _ a
  | left a _ h => rw [evaluate_left]; exact q.mul a _ h
  | right a _ h => rw [evaluate_right]; exact q.mul a _ h

structure PrimeTest (V : Set I) (l : ℕ) : Prop where
  projected : ∀ (S : ClosedSimpleClasses ℂ C) (y : I), ¬ Row V (projectedTrace S y)
  row : ∀ i ∈ V, ∀ m : ℤ, Row V (m • Pi.single i 1) → (l : ℤ) ∣ m
  pair : ∀ i ∈ V, ∀ j ∈ V, ∀ m : ℤ, m • signedCoefficient C i j ∈ squareRows V → (l : ℤ) ∣ m
  cross : ∀ (n m : ℕ) (y : I) (t : ℤ),
    (t * k y n * k (fusionDualClass ℂ y) m) • traceVector C (overlap n m y) ∈ squareRows V →
      (l : ℤ) ∣ t
  cert : ∀ t, Certificate V t → (l : ℤ) ∣ t

theorem common_prime {V : Set I} (real : Realized V) :
    ∃ l : ℕ, l.Prime ∧ PrimeTest V l := by
  let := numberField (d) (dim_integral C)
  obtain ⟨A,cr,fr,v,onto,hd,soc,rfl⟩ := real
  let s := simpleDoubleDualIso (C := C) ℂ
  obtain ⟨Q,q,van⟩ := intrinsic_kernel v s hd
  let D := ∑ i : I, u i ^ 2
  let W (n : ℕ) (x : I) := ∑ i ∈ univ.filter (· ∈ piece C n x), u i ^ 2
  have eq (n : ℕ) (x : I) : D = k x n * W n x := by
    apply injective (K)
    simp only [D,W,map_sum,map_pow,map_mul,map_natCast,lift_val]
    rw [← intrinsicDimension_eq_sum C s]
    exact index_weight s x n
  obtain ⟨l,prime,_,units⟩ := residue_prime hd soc
  let J := RingHom.ker v
  let L : (I → ℤ) →ₗ[ℤ] 𝓞 (K) := {
    toFun r := ∑ i, (r i : 𝓞 (K)) * u i
    map_add' := by intros; simp [add_mul,sum_add_distrib]
    map_smul' := by intros; simp [zsmul_eq_mul,mul_sum,mul_assoc] }
  have ev (r : I → ℤ) : emb (K) (L r) = evaluate C r := by
    change emb (K) (∑ i, (r i : 𝓞 (K)) * u i) = _
    simp only [map_sum,map_mul,map_intCast,lift_val]
    rfl
  have mem (r : I → ℤ) : evaluate C r ∈ Q ↔ L r ∈ J := by
    rw [← ev,van]; rfl
  have killed {r : I → ℤ} (rel : Row {i | v (u i) ≠ 0} r) : L r ∈ J := by
    apply (mem _).mp
    refine rel.killed q ?_ ?_ ?_
    · intro x hx y m ok
      have div : u x ∣ (m : 𝓞 (K)) * u y := by
        apply (divides_iff (K) _ _ ((signed_weights C).nonzero x)).mpr
        rwa [map_mul,map_intCast,lift_val,lift_val,mul_div_assoc]
      rw [show (m : ℂ) * d y = emb (K) ((m : 𝓞 (K)) * u y) by rw [map_mul,map_intCast,lift_val],van]
      obtain ⟨b,hb⟩ := div
      rw [hb,map_mul,show v (u x) = 0 from not_not.mp hx,zero_mul]
    · rintro a t ⟨c,hc,eqc⟩ ha
      by_cases h : evaluate C a = 0
      · rw [eqc,h,mul_zero]
        exact Q.zero_mem
      have div : L a ∣ L t := by
        apply (divides_iff (K) _ _ (by rwa [ev])).mpr
        rwa [ev,ev,eqc,mul_div_cancel_right₀ _ h]
      obtain ⟨b,hb⟩ := div
      apply (mem _).mpr
      rw [hb]
      exact J.mul_mem_right _ ((mem _).mp ha)
    intro a b t fac ha hb
    rw [← ev,van]
    apply cancel_square v onto hd soc
    obtain ⟨z,j,c,e⟩ := fac.equation
    have em : L t * D = (c : 𝓞 (K)) * W j z * (L a * L b) := by
      rw [eq j z]
      apply injective (K)
      simp only [map_mul,map_natCast,ev]
      linear_combination emb (K) (W j z) * e
    rw [em]
    exact (J*J).mul_mem_left _ (Ideal.mul_mem_mul ((mem _).mp ha) ((mem _).mp hb))
  have single (i : I) (m : ℤ) : L (m • Pi.single i 1) = (m : 𝓞 (K)) * u i := by
    apply injective (K)
    rw [ev,map_smul,evaluate_single,zsmul_eq_mul,map_mul,map_intCast,lift_val]
  have sqmem : squareRows {i | v (u i) ≠ 0} ≤
      Submodule.comap L ((J*J).restrictScalars ℤ) := by
    refine Submodule.span_le.mpr ?_
    rintro t ⟨a,b,ha,hb,rfl⟩
    change L (product a b) ∈ J * J
    have e : L (product a b) = L a * L b := by
      apply injective (K)
      rw [ev,evaluate_products,map_mul,ev,ev]
    rw [e]
    exact Ideal.mul_mem_mul (killed ha) (killed hb)
  have live (i : I) (hi : v (u i) ≠ 0) (m : ℤ) (miss : ¬ (l : ℤ) ∣ m) :
      v ((m : 𝓞 (K)) * u i) ≠ 0 := by
    rw [map_mul,map_intCast]
    exact fun h => hi ((units m miss).mul_right_eq_zero.mp h)
  refine ⟨l,prime,⟨?_,?_,?_,?_,?_⟩⟩
  · intro S y h
    apply q.subcategory S
    rw [← evaluate_projectedTrace S y,mem]
    exact killed h
  · intro i hi m rel
    by_contra miss
    apply live i hi m miss
    rw [← single]
    exact killed rel
  · intro i hi j hj m rel
    by_contra miss
    apply product_survives v onto hd soc (live i hi m miss) (b := u j) hj
    have e : (m : 𝓞 (K)) * u i * u j = L (m • signedCoefficient C i j) := by
      apply injective (K)
      rw [ev,map_smul,evaluate_product,zsmul_eq_mul,map_mul,map_mul,map_intCast,lift_val,lift_val,mul_assoc]
    rw [e]
    exact sqmem rel
  · intro n m y t rel
    by_contra miss
    apply product_survives v onto hd soc (a := (t : 𝓞 (K)) * D) (b := D) _ hd
    · have e : (t : 𝓞 (K)) * D * D =
          L ((t * k y n * k (fusionDualClass ℂ y) m) • traceVector C (overlap n m y)) *
          ∑ j ∈ univ.filter (· ∈ doubleOrbit n m y), u j ^ 2 := by
        apply injective (K)
        rw [map_mul,map_mul,map_mul,ev,map_smul,evaluate_trace,zsmul_eq_mul]
        have em : emb (K) D = categoricalDimOfIso ℂ s := by
          simp only [D,map_sum,map_pow,lift_val,intrinsicDimension_eq_sum C s]
        rw [em,mul_assoc,← sq,overlap_mass s n m y]
        simp only [map_sum,map_pow,lift_val,map_intCast,Int.cast_mul,Int.cast_natCast,mass]
        ring
      rw [e]
      exact (J*J).mul_mem_right _ (sqmem rel)
    rw [map_mul,map_intCast]
    exact fun z => hd ((units t miss).mul_right_eq_zero.mp z)
  intro t cert
  obtain ⟨n,r,y,z,cover⟩ := cert
  have term (i : I) (hi : i ∈ piece C n y) :
      ((t : 𝓞 (K)) * k y n * k z r) * u i ^ 2 ∈ J * J := by
    by_cases vi : v (u i) = 0
    · rw [sq]
      exact (J*J).mul_mem_left _ (Ideal.mul_mem_mul (show u i ∈ J from vi) vi)
    obtain ⟨m,⟨b,hb⟩,rel⟩ := cover i ⟨hi,vi⟩
    have mem : (m : 𝓞 (K)) * u i ∈ J := by
      rw [← single]
      exact killed rel
    have c : (t : 𝓞 (K)) * k y n * k z r = (m : 𝓞 (K))^2 * b := by
      simpa only [Int.cast_mul,Int.cast_natCast,Int.cast_pow] using congrArg (Int.cast (R := 𝓞 (K))) hb
    rw [c,mul_right_comm,← mul_pow,sq]
    exact (J*J).mul_mem_right _ (Ideal.mul_mem_mul mem mem)
  have vanish : v ((t : 𝓞 (K)) * D) = 0 := by
    apply cancel_square v onto hd soc
    have e : (t : 𝓞 (K)) * D * D =
        ((t : 𝓞 (K)) * k y n * k z r) * W n y * W r z := by
      nth_rw 1 [eq n y]
      rw [eq r z]
      ring
    rw [e]
    apply Ideal.mul_mem_right
    unfold W
    rw [mul_sum]
    exact (J*J).sum_mem fun i hi => term i (mem_filter.mp hi).2
  rw [map_mul,map_intCast] at vanish
  by_contra miss
  exact hd ((units t miss).mul_right_eq_zero.mp vanish)

/-- All conditions are purely in terms of labels and signed coefficients.
There is no grading restriction or choice of pivotal structure. -/
theorem simultaneous (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep) (x : I)
    (fail : ¬ IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x))) :
    ∃ V ⊆ bad C x, ∃ l : ℕ, l.Prime ∧ ProjectedTest V ∧
      (∀ n, ObstructionSet C n x V) ∧
      (∀ n y, SignedOrbit ((B).upperCentralSeries n) y V) ∧
      PrimeTest V l := by
  obtain ⟨V,sub,real,test,ob,edges⟩ := stage_survivors s x fail
  obtain ⟨l,prime,div⟩ := common_prime real
  exact ⟨V,sub,l,prime,test,ob,edges,div⟩

/-- The two certificates can use unrelated orbits, matrices and stages. -/
theorem of_coprime (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep) (x : I)
    (cover : ∀ V : Set I, ProjectedTest V → (∀ n, ObstructionSet C n x V) →
      (∀ n y, SignedOrbit ((B).upperCentralSeries n) y V) →
      ∃ a b, Certificate V a ∧ Certificate V b ∧ IsCoprime a b) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x)) := by
  by_contra fail
  obtain ⟨V,_,l,prime,test,ob,edges,div⟩ := simultaneous s x fail
  obtain ⟨a,b,ha,hb,cop⟩ := cover V test ob edges
  exact (Nat.prime_iff_prime_int.mp prime).not_isUnit (cop.isUnit_of_dvd' (div.cert a ha) (div.cert b hb))

theorem of_certificates (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep) (x : I)
    (cover : ∀ l : ℕ, l.Prime → ∃ t, Certificate (bad C x) t ∧ ¬ (l : ℤ) ∣ t) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x)) := by
  by_contra fail
  obtain ⟨V,sub,l,prime,_,_,_,test⟩ := simultaneous s x fail
  obtain ⟨t,cert,miss⟩ := cover l prime
  exact miss (test.cert t (cert.restrict sub))

end SignedElimination
end CatLib.Frobenius.Tower

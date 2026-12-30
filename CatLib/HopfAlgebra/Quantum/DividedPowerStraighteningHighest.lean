/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 17:54:17 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.DividedPowerStraighteningSpanning
public import CatLib.HopfAlgebra.Quantum.HighestQuotient

/-! # The toral character and negative generation of a cyclic highest module

For a label strictly below each local factorial zero, the string bounds
determine the eigenvalue of *every* toral binomial on the highest vector.
The ordinary raising formula handles the small orders. All higher orders
follow from the vanishing of the corresponding lowering divided powers.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig
open Finset
open LaurentPolynomial (T)
set_option backward.isDefEq.respectTransparency false
universe u
variable {k ι : Type u} [Field k] (D : Datum k ι) (a : ι → ℕ)
local notation "S" => Specialized D
local notation "π" => project D a
local notation "v₀" => highestVector D a
local notation "ρ" => ModuleRep.ρ (highestQuotient D a)

theorem highestVector_weight_inv (i : ι) :
    ρ (specialize D (torusInv D i)) v₀ = weight (D.param i) (-(a i : ℤ)) • v₀ := by
  have he : specialize D (torusInv D i) * specialize D (torus D i) = 1 :=
    (generator_relations D).inv_left i
  calc
    _ = ρ (specialize D (torusInv D i))
          (weight (D.param i) (-(a i : ℤ)) • ρ (specialize D (torus D i)) v₀) := by
      rw [highestVector_weight, smul_smul, ← weight_add, neg_add_cancel, weight_zero, one_smul]
    _ = _ := by rw [map_smul, ← Module.End.mul_apply, ← map_mul, he, map_one]; rfl

theorem highestVector_factor (i : ι) (c : ℤ) :
    ρ (factor D i c) v₀ = quantumInteger k (D.param i) (a i+c) • v₀ := by
  simp only [factor, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply,
    highestVector_weight, highestVector_weight_inv, smul_smul, ← weight_add, ← sub_smul,
    quantumInteger, ← weight_eq]
  rw [add_comm c, add_comm (-c), ← neg_add, Datum.coeff, div_eq_mul_inv, mul_comm]

theorem highestVector_raise (i : ι) (n : ℕ) :
    ρ (dp D .pos i 1) (ρ (dp D .neg i (n+1)) v₀) =
      quantumInteger k (D.param i) (a i - (n : ℤ)) • ρ (dp D .neg i n) v₀ := by
  rw [← Module.End.mul_apply, ← map_mul, dp_pos_one_mul_neg, map_add, LinearMap.add_apply,
    map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, highestVector_pos D a i 1
      (by decide), map_zero, zero_add, highestVector_factor, map_smul, sub_eq_add_neg]

private theorem diagonal (i : ι) (t : ℕ) :
    ρ (dp D .pos i t) (ρ (dp D .neg i t) v₀) = ρ (toralBinomial D i 0 t) v₀ := by
  rw [← Module.End.mul_apply, ← map_mul, dp_straightening, min_self, map_sum,
    LinearMap.sum_apply, sum_eq_single_of_mem t (mem_range.mpr (Nat.lt_succ_self _))]
  · rw [Nat.sub_self, dp_zero, dp_zero, mul_one, one_mul, show 2*(t : ℤ)-t-t = 0 by omega]
  · intro j hj hj'
    rw [mem_range] at hj
    rw [map_mul, Module.End.mul_apply, highestVector_pos D a i _ (by omega), map_zero]

private theorem string_pow (i : ι) (n t : ℕ) (ht : n+t ≤ a i) :
    quantumFactorial (D.param i) (a i - (n+t)) •
      ρ (dp D .pos i 1 ^ t) (ρ (dp D .neg i (n+t)) v₀) =
      quantumFactorial (D.param i) (a i - n) • ρ (dp D .neg i n) v₀ := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [← add_assoc, pow_succ, map_mul, Module.End.mul_apply, highestVector_raise, map_smul,
      smul_smul, ← Nat.cast_sub (show n+t ≤ a i by omega),
      show a i - (n+t) = a i - (n+t+1) + 1 by omega, ← quantumFactorial_succ,
      ← show a i - (n+t) = a i - (n+t+1) + 1 by omega]
    exact ih (by omega)

private theorem factorial_sub_ne_zero (q : kˣ) {m n : ℕ}
    (h : quantumFactorial q m ≠ 0) (hn : n ≤ m) : quantumFactorial q (m-n) ≠ 0 := by
  rw [← quantumChoose_mul_factorials q m n hn, mul_ne_zero_iff, mul_ne_zero_iff] at h
  exact h.2.2

/-- Gaussian action on the entire simple-root string, including the two endpoints. -/
theorem highestVector_string (i : ι) (hi : quantumFactorial (D.param i) (a i) ≠ 0)
    (n t : ℕ) (ht : n+t ≤ a i) :
    ρ (dp D .pos i t) (ρ (dp D .neg i (n+t)) v₀) =
      quantumChoose (D.param i) (a i - n) t • ρ (dp D .neg i n) v₀ := by
  have e := string_pow D a i n t ht
  rw [ordinary_pow, map_smul, LinearMap.smul_apply, smul_smul, mul_comm, ← Nat.sub_sub] at e
  have hc := quantumChoose_mul_factorials (D.param i) (a i - n) t (by omega)
  have hn := factorial_sub_ne_zero _ hi (show n ≤ a i by omega)
  rw [← hc, mul_ne_zero_iff] at hn
  apply smul_right_injective _ hn.2
  dsimp only
  rw [e, smul_smul, mul_comm, hc]

/-- All unshifted toral binomials act by the specialized Gaussian coefficients. -/
theorem highestVector_binomial (i : ι) (hi : quantumFactorial (D.param i) (a i) ≠ 0) (t : ℕ) :
    ρ (toralBinomial D i 0 t) v₀ = quantumChoose (D.param i) (a i) t • v₀ := by
  rw [← diagonal]
  by_cases h : t ≤ a i
  · simpa using highestVector_string D a i hi 0 t (by omega)
  · rw [highestVector_neg D a i _ (lt_of_not_ge h), map_zero,
      quantumChoose_eq_zero _ (lt_of_not_ge h), zero_smul]

theorem BoundedHighest.raise_string {X : FiniteModuleRep k S} {x : X.V}
    (hx : BoundedHighest D a X x) (i : ι) (hi : quantumFactorial (D.param i) (a i) ≠ 0)
    (n t : ℕ) (ht : n+t ≤ a i) :
    X.ρ (dp D .pos i t) (X.ρ (dp D .neg i (n+t)) x) =
      quantumChoose (D.param i) (a i - n) t • X.ρ (dp D .neg i n) x := by
  have h := congrArg (ModuleRep.linear (highestLift D a hx)).hom
    (highestVector_string D a i hi n t ht)
  rw [ModuleRep.comm, ModuleRep.comm, map_smul, ModuleRep.comm, highestLift_vector] at h
  exact h

theorem BoundedHighest.binomial {X : FiniteModuleRep k S} {x : X.V} (hx : BoundedHighest D a X x)
    (i : ι) (hi : quantumFactorial (D.param i) (a i) ≠ 0) (t : ℕ) :
    X.ρ (toralBinomial D i 0 t) x = quantumChoose (D.param i) (a i) t • x := by
  have h := congrArg (ModuleRep.linear (highestLift D a hx)).hom
    (highestVector_binomial D a i hi t)
  rw [ModuleRep.comm, map_smul, highestLift_vector] at h
  exact h

private theorem string_independent {M : Type*} [AddCommGroup M] [Module k M] {m : ℕ}
    (q : kˣ) (hq : quantumFactorial q m ≠ 0) {x : M} (hx : x ≠ 0)
    (v : ℕ → M) (e : ℕ → Module.End k M)
    (diag : ∀ t, t ≤ m → e t (v t) = quantumChoose q m t • x)
    (vanish : ∀ t j, j < t → e t (v j) = 0) :
    LinearIndependent k (fun t : Fin (m+1) => v t) := by
  classical
  refine Fintype.linearIndependent_iff.mpr fun c hc j => ?_
  by_contra hj
  let s := univ.filter fun t => c t ≠ 0
  have hs : s.Nonempty := ⟨j, mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  let r := s.max' hs
  have hr : c r ≠ 0 := (mem_filter.mp (max'_mem s hs)).2
  have hm : r.val ≤ m := Nat.le_of_lt_succ r.isLt
  have h := congrArg (e r) hc
  simp only [map_sum, map_smul, map_zero] at h
  rw [sum_eq_single_of_mem r (mem_univ _)] at h
  · rw [diag r hm] at h
    rw [← quantumChoose_mul_factorials q m r hm, mul_ne_zero_iff] at hq
    exact (smul_ne_zero hr (smul_ne_zero hq.1 hx)) h
  · intro t _ ht
    by_cases ht' : c t = 0
    · rw [ht', zero_smul]
    have htr : t ≤ r := le_max' s t (mem_filter.mpr ⟨mem_univ _,ht'⟩)
    rw [vanish _ _ (Fin.lt_def.mp (lt_of_le_of_ne htr ht)), smul_zero]

/-- The lowering string is independent whenever the universal highest vector is nonzero. -/
theorem highestVector_string_independent (hv : v₀ ≠ 0) (i : ι)
    (hi : quantumFactorial (D.param i) (a i) ≠ 0) :
    LinearIndependent k (fun t : Fin (a i+1) => ρ (dp D .neg i t) v₀) := by
  refine string_independent (D.param i) hi hv (fun t => ρ (dp D .neg i t) v₀)
    (fun t => ρ (dp D .pos i t)) ?_ ?_
  · intro t _
    exact (diagonal D a i t).trans (highestVector_binomial D a i hi t)
  · intro t j hj
    rw [← Module.End.mul_apply, ← map_mul, dp_straightening, min_eq_right hj.le,
      map_sum, LinearMap.sum_apply]
    refine sum_eq_zero fun l hl => ?_
    rw [mem_range] at hl
    rw [map_mul, Module.End.mul_apply, highestVector_pos D a i _ (by omega), map_zero]

/-- Divided lowering gives an independent string of exactly the prescribed length. -/
theorem BoundedHighest.string_independent {X : FiniteModuleRep k S} {x : X.V}
    (hx : BoundedHighest D a X x) (hne : x ≠ 0) (i : ι)
    (hi : quantumFactorial (D.param i) (a i) ≠ 0) :
    LinearIndependent k (fun t : Fin (a i+1) => X.ρ (dp D .neg i t) x) := by
  refine Lusztig.string_independent (D.param i) hi hne (fun t => X.ρ (dp D .neg i t) x)
    (fun t => X.ρ (dp D .pos i t)) ?_ ?_
  · intro t ht
    simpa using hx.raise_string D a i hi 0 t (by omega)
  · exact fun _ _ h => hx.toHighest.dp_action_zero D i h

theorem BoundedHighest.lowering_eq_zero_iff {X : FiniteModuleRep k S} {x : X.V}
    (hx : BoundedHighest D a X x) (hne : x ≠ 0) (i : ι)
    (hi : quantumFactorial (D.param i) (a i) ≠ 0) (r : ℕ) :
    X.ρ (dp D .neg i r) x = 0 ↔ a i < r := by
  refine ⟨fun h => lt_of_not_ge fun hr => ?_, hx.lower i r⟩
  have he := hx.raise_string D a i hi 0 r (by omega)
  rw [zero_add, h, map_zero, Nat.sub_zero, dp_zero, map_one, Module.End.one_apply] at he
  rw [← quantumChoose_mul_factorials (D.param i) (a i) r hr, mul_ne_zero_iff] at hi
  exact (smul_ne_zero hi.1 hne) he.symm

/-- Pascal recurrence after specialization, valid at singular orders. -/
theorem toralBinomial_step {k ι : Type*} [Field k] (D : Datum k ι) (i : ι) (c : ℤ) (t : ℕ) :
    toralBinomial D i (c+1) (t+1) =
      weight (D.param i) (t+1) • toralBinomial D i c (t+1) +
      weight (D.param i) (t-c) • (specialize D (torusInv D i) * toralBinomial D i c t) := by
  have e : integralBinomial D i (c+1) (t+1) =
      (T (D.d i * (t+1 : ℤ)) : Coeff) • integralBinomial D i c (t+1) +
      (T (D.d i * (t-c)) : Coeff) • (torusInv D i * integralBinomial D i c t) := by
    apply Subtype.ext
    simp only [Subalgebra.coe_mul, Subalgebra.coe_add, Subalgebra.coe_smul,
      ← IsScalarTower.algebraMap_smul Frac (R := Coeff), map_local_weight _ _ generic_weight]
    exact genericBinomial_step D i c t
  have he := congrArg (specialize D) e
  simp only [map_add, specialize_smul, map_mul, map_local_weight _ _ (eval_weight _)] at he
  exact he

private theorem project_binomial_scalar (i : ι)
    (hi : quantumFactorial (D.param i) (a i) ≠ 0) (c : ℤ) (t : ℕ) :
    ∃ z : k, π (toralBinomial D i c t) = z • v₀ := by
  induction t generalizing c with
  | zero =>
    refine ⟨1, ?_⟩
    rw [toralBinomial_zero, one_smul]
    rfl
  | succ t ih =>
    have shift (d : ℤ) : ∃ z : k, π (toralBinomial D i (d+1) (t+1)) =
        weight (D.param i) (t+1) • π (toralBinomial D i d (t+1)) + z • v₀ := by
      obtain ⟨z,hz⟩ := ih d
      rw [toralBinomial_step, map_add, map_smul, map_smul, project_mul, hz, map_smul,
        highestVector_weight_inv, smul_smul, smul_smul]
      exact ⟨_,rfl⟩
    induction c with
    | zero => exact ⟨_, (project_eq_action D a _).trans (highestVector_binomial D a i hi _)⟩
    | succ c hc =>
      obtain ⟨z,hz⟩ := hc
      obtain ⟨w,hw⟩ := shift c
      rw [hw, hz, smul_smul, ← add_smul]
      exact ⟨_,rfl⟩
    | pred c hc =>
      obtain ⟨z,hz⟩ := hc
      obtain ⟨w,hw⟩ := shift (-(c : ℤ)-1)
      rw [sub_add_cancel, hz, ← sub_eq_iff_eq_add, ← sub_smul] at hw
      exact ⟨_, (inv_smul_eq_iff₀ (show weight (D.param i) (t+1) ≠ 0 from
        Units.ne_zero _)).mpr hw |>.symm.trans (smul_smul _ _ _)⟩

/-- The toral part preserves the highest line. The factorial condition only
concerns the simple coordinates of the label. -/
theorem project_toral (ha : ∀ i, quantumFactorial (D.param i) (a i) ≠ 0)
    {r : S} (hr : r ∈ toralPart D) : ∃ z : k, π r = z • v₀ := by
  induction hr using Algebra.adjoin_induction with
  | mem r hr =>
    rcases hr with ⟨i,rfl⟩ | ⟨i,rfl⟩ | ⟨i,c,t,rfl⟩
    · exact ⟨_, (project_eq_action D a _).trans (highestVector_weight D a i)⟩
    · exact ⟨_, (project_eq_action D a _).trans (highestVector_weight_inv D a i)⟩
    · exact project_binomial_scalar D a i (ha i) c t
  | algebraMap c =>
    refine ⟨c, ?_⟩
    rw [Algebra.algebraMap_eq_smul_one, map_smul]
    rfl
  | add x y _ _ hx hy =>
    obtain ⟨z,hz⟩ := hx
    obtain ⟨w,hw⟩ := hy
    exact ⟨z+w, by rw [map_add, hz, hw, add_smul]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨z,hz⟩ := hx
    obtain ⟨w,hw⟩ := hy
    exact ⟨w*z, by rw [project_mul, hw, map_smul, ← project_eq_action, hz, smul_smul]⟩

private theorem project_positive {e : S} (he : e ∈ rootPart D .pos) :
    ∃ z : k, π e = z • v₀ := by
  refine rootPart_induction D .pos (P := fun e => ∃ z : k, π e = z • v₀) he ?_ ?_ ?_ ?_
  · exact ⟨1, (one_smul k v₀).symm⟩
  · rintro c x ⟨z,hz⟩
    exact ⟨c*z, by rw [map_smul, hz, smul_smul]⟩
  · rintro x y ⟨z,hz⟩ ⟨w,hw⟩
    exact ⟨z+w, by rw [map_add, hz, hw, add_smul]⟩
  · rintro i n x ⟨z,hz⟩
    cases n with
    | zero => exact ⟨z, by rw [dp_zero, one_mul, hz]⟩
    | succ n =>
      exact ⟨0, by rw [project_mul, hz, map_smul, highestVector_pos D a i _ (Nat.succ_pos _),
        smul_zero, zero_smul]⟩

/-- In the cyclic quotient every class has a representative in the negative half. -/
theorem project_negative (ha : ∀ i, quantumFactorial (D.param i) (a i) ≠ 0) (r : S) :
    ∃ f ∈ rootPart D .neg, π f = π r := by
  have hr : r ∈ triangularSpan D := by rw [triangularSpan_eq_top]; exact Submodule.mem_top
  induction hr using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨f,hf,h,hh,e,he,rfl⟩ := hy
    obtain ⟨z,hz⟩ := project_positive D a he
    obtain ⟨w,hw⟩ := project_toral D a ha hh
    refine ⟨_, (rootPart D .neg).smul_mem hf (z*w), ?_⟩
    rw [map_smul, project_mul, hz, map_smul, ← project_eq_action, project_mul,
      hw, map_smul, ← project_eq_action, smul_smul]
  | zero => exact ⟨0, (rootPart D .neg).zero_mem, rfl⟩
  | add y w _ _ hy hw =>
    obtain ⟨f,hf,ef⟩ := hy
    obtain ⟨g,hg,eg⟩ := hw
    exact ⟨_, (rootPart D .neg).add_mem hf hg, by rw [map_add, map_add, ef, eg]⟩
  | smul z y _ hy =>
    obtain ⟨f,hf,ef⟩ := hy
    exact ⟨_, (rootPart D .neg).smul_mem hf z, by rw [map_smul, map_smul, ef]⟩

theorem highestVector_cyclic_negative (ha : ∀ i, quantumFactorial (D.param i) (a i) ≠ 0)
    (y : (highestQuotient D a).V) : ∃ f ∈ rootPart D .neg, ρ f v₀ = y := by
  obtain ⟨r,rfl⟩ := highestVector_cyclic D a y
  obtain ⟨f,hf,ef⟩ := project_negative D a ha r
  exact ⟨f,hf, by rw [← project_eq_action, ← project_eq_action, ef]⟩

theorem BoundedHighest.negative_action {X : FiniteModuleRep k S} {x : X.V}
    (hx : BoundedHighest D a X x) (ha : ∀ i, quantumFactorial (D.param i) (a i) ≠ 0)
    (r : S) : ∃ f ∈ rootPart D .neg, X.ρ f x = X.ρ r x := by
  obtain ⟨f,hf,ef⟩ := project_negative D a ha r
  exact ⟨f,hf, by rw [← highestLift_project D a hx, ← highestLift_project D a hx, ef]⟩

end CatLib.QuantumGroup.Lusztig

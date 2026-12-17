/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:35:06 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.HighestString

/-! # Lowest strings and bounds on raising depth

The Chevalley involution gives straightening in the opposite order. A
single shifted Pascal recursion then recovers a lowest vector of coordinate
`-m` from its `m`-th raising. This implies that every nonzero vector in
that weight admits some nonzero raising of order at least `m`.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig
open Module Finset
set_option backward.isDefEq.respectTransparency false
variable {k ι : Type} [Field k] (D : Datum k ι) (i : ι)

theorem chevalley_cartanFactor (c : ℤ) :
    chevalley D (cartanFactor D i c) = -cartanFactor D i (-c) := by
  rw [cartanFactor, cartanFactor, map_smul, map_sub, map_smul, map_smul, K, Kinv,
    chevalley_gen, chevalley_gen, reflect, reflect, neg_neg, smul_sub, smul_sub, neg_sub]

/-- The order of the factors in the toral binomial reverses under reflection. -/
theorem chevalley_genericBinomial (c : ℤ) (t : ℕ) :
    chevalley (generic D) (genericBinomial D i c t) =
      (-1)^t * genericBinomial D i (t-c-1) t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hn : quantumInteger Frac ((generic D).param i) (t+1 : ℕ) ≠ 0 :=
      integer_ne_zero (D.pos i) (Nat.succ_pos _)
    apply smul_right_injective _ hn
    dsimp only
    rw [← map_smul, genericBinomial_last, map_mul, chevalley_cartanFactor, ih,
      ← mul_smul_comm, genericBinomial_first, Nat.cast_succ,
      show (t : ℤ)+1-c-1 = -(c-t) by omega, show -(c-(t : ℤ))-1 = t-c-1 by omega,
      pow_succ]
    let y := cartanFactor (generic D) i (-(c-t))
    let z := genericBinomial D i (t-c-1) t
    let h : U (generic D) := (-1)^t
    rw [mul_neg_one h, neg_mul y (h*z), neg_mul h (y*z),
      ← mul_assoc, ((Commute.neg_one_right y).pow_right t).eq, mul_assoc]

theorem power_straightening_opposite (a b : ℕ) :
    power D .neg i a * power D .pos i b =
      ∑ j ∈ range (min a b + 1), power D .pos i (b-j) *
        ((-1)^j * integralBinomial D i (a+b-j-1) j) * power D .neg i (a-j) := by
  apply (show Function.Injective (integral D).val from Subtype.val_injective)
  have e := congrArg (chevalley (generic D)) (divided_straightening D i a b)
  have ep (r : ℕ) : chevalley (generic D) (divided D .pos i r) = divided D .neg i r := by
    simp only [divided, root, map_smul, map_pow, E, chevalley_gen, reflect, F]
  have en (r : ℕ) : chevalley (generic D) (divided D .neg i r) = divided D .pos i r := by
    simp only [divided, root, map_smul, map_pow, E, chevalley_gen, reflect, F]
  simp only [map_sum, map_mul, ep, en, chevalley_genericBinomial,
    show ∀ j : ℕ, (j : ℤ)-(2*j-a-b)-1 = a+b-j-1 by intro j; omega] at e
  simp only [map_sum, map_mul, map_pow]
  exact e

/-- Opposite straightening over the specialized algebra. -/
theorem dp_straightening_opposite (a b : ℕ) :
    dp D .neg i a * dp D .pos i b =
      ∑ j ∈ range (min a b + 1), dp D .pos i (b-j) *
        ((-1)^j * toralBinomial D i (a+b-j-1) j) * dp D .neg i (a-j) := by
  have h : specialize D (-1) = -1 := by rw [map_neg (specialize D) 1, map_one]
  simpa only [dp, toralBinomial, map_sum, map_mul, map_pow, h] using
    congrArg (specialize D) (power_straightening_opposite D i a b)

namespace WeightModule
variable {D i} {X : WeightModule D} {a : ι → ℤ} {x : X.obj.V}

/-- The Gaussian binomial with upper index `-1` is `(-1)^t`. -/
theorem IntegralWeight.binomial_neg_one (hx : X.IntegralWeight a x) (i : ι) (t : ℕ) :
    X.obj.ρ (toralBinomial D i (-a i-1) t) x = (-1 : k)^t • x := by
  induction t with
  | zero => simp
  | succ t ih =>
    have e := toralBinomial_step D i (-a i-1) t
    rw [sub_add_cancel] at e
    have h := hx.normalized i t
    rw [e, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, map_smul,
      LinearMap.smul_apply, map_mul, Module.End.mul_apply, ih, map_smul,
      (X.hasWeight_of_proj hx.proj).inv D, smul_comm ((-1 : k)^t), smul_smul,
      ← weight_add, show (t : ℤ)-(-a i-1) + -a i = t+1 by omega,
      ← smul_add] at h
    rw [pow_succ, mul_neg_one, neg_smul, eq_neg_iff_add_eq_zero]
    exact (smul_eq_zero.mp h).resolve_left (Units.ne_zero _)

theorem LowestAt.recover (hx : X.LowestAt i a x) {m : ℕ} (hm : a i = -(m : ℤ)) :
    X.obj.ρ (dp D .neg i m) (X.obj.ρ (dp D .pos i m) x) = x := by
  rw [← Module.End.mul_apply, ← map_mul, dp_straightening_opposite, min_self, map_sum,
    LinearMap.sum_apply, sum_eq_single_of_mem m (mem_range.mpr (Nat.lt_succ_self _))]
  · rw [Nat.sub_self, dp_zero, dp_zero, one_mul, mul_one, map_mul, Module.End.mul_apply,
      show (m : ℤ)+m-m-1 = -a i-1 by omega, hx.binomial_neg_one,
      show (-1 : Specialized D)^m = (-1 : k)^m • (1 : Specialized D) by
        rw [← Algebra.algebraMap_eq_smul_one, map_pow, map_neg, map_one],
      map_smul X.obj.ρ, LinearMap.smul_apply, map_one, Module.End.one_apply,
      smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul]
  · intro j hj hj'
    rw [mem_range] at hj
    rw [map_mul, Module.End.mul_apply, hx.killed _ (by omega), map_zero]

theorem max_order (i : ι) (s : Half) (hne : x ≠ 0) :
    ∃ r : ℕ, X.obj.ρ (dp D s i r) x ≠ 0 ∧ ∀ t > r, X.obj.ρ (dp D s i t) x = 0 := by
  classical
  obtain ⟨m,hm⟩ := X.p.integrable i
  let u := (range (m+1)).filter (fun t => X.obj.ρ (dp D s i t) x ≠ 0)
  have hu : u.Nonempty := ⟨0, by simp [u,hne]⟩
  have e := mem_filter.mp (show u.max' hu ∈ u from max'_mem u hu)
  refine ⟨u.max' hu,e.2,?_⟩
  intro t ht
  by_cases he : m < t
  · rw [hm t he s, LinearMap.zero_apply]
  by_contra hn
  exact ht.not_ge (le_max' u t (mem_filter.mpr ⟨mem_range.mpr (by omega),hn⟩))

/-- Straightening transports a raising bound through an arbitrary lowering. -/
theorem raise_after_lower_zero {r n t : ℕ}
    (hr : ∀ u > r, X.obj.ρ (dp D .pos i u) x = 0) (ht : n+r < t) :
    X.obj.ρ (dp D .pos i t) (X.obj.ρ (dp D .neg i n) x) = 0 := by
  rw [← Module.End.mul_apply, ← map_mul, dp_straightening, map_sum, LinearMap.sum_apply]
  refine sum_eq_zero fun j hj => ?_
  rw [mem_range] at hj
  rw [map_mul, Module.End.mul_apply, hr _ (by omega), map_zero]

/-- In negative degree the order of some nonzero raising must be at
least the absolute value of the simple coordinate. -/
theorem IntegralWeight.depth_bound (hx : X.IntegralWeight a x) (hne : x ≠ 0)
    {r : ℕ} (hr : ∀ t > r, X.obj.ρ (dp D .pos i t) x = 0) : 0 ≤ a i + r := by
  obtain ⟨n,hn,hmax⟩ := max_order i .neg (X := X) hne
  have hy : X.LowestAt i (a + displacement D .neg i n) (X.obj.ρ (dp D .neg i n) x) := by
    refine ⟨hx.shift .neg i n, ?_⟩
    intro t ht
    rw [← Module.End.mul_apply, ← map_mul, dp_mul, map_smul, LinearMap.smul_apply,
      hmax _ (by omega), smul_zero]
  by_contra! hs
  let m := (2*(n : ℤ) - a i).toNat
  have hm : (a + displacement D .neg i n) i = -(m : ℤ) := by
    simp only [Pi.add_apply, displacement, D.diag, m]
    omega
  have e := hy.recover hm
  rw [raise_after_lower_zero hr (show n+r < m by unfold m; omega), map_zero] at e
  exact hn e.symm

end WeightModule
end CatLib.QuantumGroup.Lusztig

/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lemmas/Hecke/SkeinDescent, Lemmas/Hecke/IsOcneanuTrace.
-/
module

public import CatLib.BraidGroup.Hecke.SkeinDescent
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The Ocneanu trace is characterized by the HOMFLY skein relation on braids

The Hecke algebra is in the normalization `T² = a T + 1`. The skein descent
of a suitably rescaled Markov invariant is the canonical Ocneanu trace.
-/

open CatLib CatLib.ArtinBraid Multiplicative

namespace CatLib.HeckeAlgebra

/-- A one-sided Markov rule, together with compatibility and the trace identity,
characterizes the Ocneanu family. -/
theorem eq_family_of_markov_right {R : Type*} [CommRing R] {a b z : R}
    {tr : ∀ n, CatLib.HeckeAlgebra R a b n →ₗ[R] R}
    (h1 : ∀ n, tr n 1 = 1)
    (hi : ∀ n (x : CatLib.HeckeAlgebra R a b n), tr (n + 1) (incl a b (Nat.le_succ n) x) = tr n x)
    (ht : ∀ n (x y : CatLib.HeckeAlgebra R a b n), tr n (x * y) = tr n (y * x))
    (hm : ∀ n (x : CatLib.HeckeAlgebra R a b (n + 1)),
      tr (n + 2) (incl a b (Nat.le_succ (n + 1)) x * T a b (n := n + 2) (Fin.last n)) =
        z * tr (n + 1) x) :
    tr = Induced.family z := by
  refine ocneanu_family_unique a b z _ _ h1 (Induced.family_one z) hi
    (Induced.family_incl z) (fun n u v => ?_) (Induced.family_mid z)
  rw [ht, ← mul_assoc, ← map_mul, hm, ht]

section SkeinMarkov

variable {K : Type*} [Field K]

/-- The rescaling that turns a Markov invariant function on braids with a skein relation
`v⁻¹ P(x σᵢ y) - v P(x σᵢ⁻¹ y) = a P(x y)` into a family of functions with the skein relation of
the Hecke algebra: on `n + 1` strands the value at `β` is `v ^ (-e(β)) * (v * τ) ^ n * P β`,
where `e` is the exponent sum; on no strand it is `1`. -/
def markovRescale (τ v : K) (P : (Σ n, GroupOn n) → K) : ∀ n, GroupOn n → K
  | 0, _ => 1
  | n + 1, β =>
    (v ^ Multiplicative.toAdd (writhe (n + 1) β))⁻¹ * (v * τ) ^ n * P ⟨n + 1, β⟩

variable {a τ v : K} {P : (Σ n, GroupOn n) → K}

/-- The rescaled functions satisfy the skein relation of the Hecke algebra. -/
theorem markovRescale_skein (hv : v ≠ 0)
    (hskein : ∀ n (x y : GroupOn n) (i : Fin (n - 1)),
      v⁻¹ * P ⟨n, x * GroupOn.σ i * y⟩ - v * P ⟨n, x * (GroupOn.σ i)⁻¹ * y⟩ =
        a * P ⟨n, x * y⟩)
    (n : ℕ) (x y : GroupOn n) (i : Fin (n - 1)) :
    markovRescale τ v P n (x * GroupOn.σ i * y) -
        markovRescale τ v P n (x * (GroupOn.σ i)⁻¹ * y) =
      a • markovRescale τ v P n (x * y) := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    have h := hskein (n + 1) x y i
    simp only [markovRescale, map_mul, map_inv, GroupOn.writhe_σ, toAdd_mul, toAdd_inv,
      toAdd_ofAdd, zpow_add₀ hv, zpow_neg, zpow_one, smul_eq_mul]
    have h' : P ⟨n + 1, x * GroupOn.σ i * y⟩ =
        v * (a * P ⟨n + 1, x * y⟩ + v * P ⟨n + 1, x * (GroupOn.σ i)⁻¹ * y⟩) := by
      rw [← h]
      field_simp
      ring
    rw [h']
    field_simp
    ring

/-- A braid with an additional free strand: under invariance by stabilisation, the skein relation
gives the value of `P` divided by `v * τ`. -/
theorem mul_apply_inclSucc_of_skein (hv : v ≠ 0) (ha : a ≠ 0) (hτ : τ * (1 - v ^ 2) = a)
    (hstab : ∀ n (β : GroupOn (n + 1)),
      P ⟨n + 2, GroupOn.inclSucc (n + 1) β * GroupOn.σ (n := n + 2) (Fin.last n)⟩ =
        P ⟨n + 1, β⟩)
    (hstab' : ∀ n (β : GroupOn (n + 1)),
      P ⟨n + 2, GroupOn.inclSucc (n + 1) β * (GroupOn.σ (n := n + 2) (Fin.last n))⁻¹⟩ =
        P ⟨n + 1, β⟩)
    (hskein : ∀ n (x y : GroupOn n) (i : Fin (n - 1)),
      v⁻¹ * P ⟨n, x * GroupOn.σ i * y⟩ - v * P ⟨n, x * (GroupOn.σ i)⁻¹ * y⟩ =
        a * P ⟨n, x * y⟩)
    (n : ℕ) (β : GroupOn (n + 1)) :
    v * τ * P ⟨n + 2, GroupOn.inclSucc (n + 1) β⟩ = P ⟨n + 1, β⟩ := by
  have h := hskein (n + 2) (GroupOn.inclSucc (n + 1) β) 1 (Fin.last n)
  rw [mul_one, mul_one, mul_one, hstab, hstab'] at h
  have h2 : 1 - v ^ 2 ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hτ
    exact ha hτ.symm
  have h3 : (1 - v ^ 2) * (v * τ * P ⟨n + 2, GroupOn.inclSucc (n + 1) β⟩ - P ⟨n + 1, β⟩) =
      0 := by
    have h4 : (1 - v ^ 2) * P ⟨n + 1, β⟩ =
        v * a * P ⟨n + 2, GroupOn.inclSucc (n + 1) β⟩ := by
      have h5 := congrArg (fun t => v * t) h
      simp only [mul_sub, ← mul_assoc, mul_inv_cancel₀ hv, one_mul] at h5
      linear_combination h5
    linear_combination (v * P ⟨n + 2, GroupOn.inclSucc (n + 1) β⟩) * hτ - h4
  exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left h2)

attribute [local instance] invertibleOne

/-- The family of linear functionals on the Hecke algebras through which the rescaled functions
factor. -/
noncomputable def markovFamily (hv : v ≠ 0)
    (hskein : ∀ n (x y : GroupOn n) (i : Fin (n - 1)),
      v⁻¹ * P ⟨n, x * GroupOn.σ i * y⟩ - v * P ⟨n, x * (GroupOn.σ i)⁻¹ * y⟩ =
        a * P ⟨n, x * y⟩)
    (τ : K) (n : ℕ) : CatLib.HeckeAlgebra K a 1 n →ₗ[K] K :=
  skeinDescent a n ⟨markovRescale τ v P n, markovRescale_skein hv hskein n⟩

/-- On the image of a braid the functional takes the rescaled value. -/
theorem markovFamily_braid (hv : v ≠ 0)
    (hskein : ∀ n (x y : GroupOn n) (i : Fin (n - 1)),
      v⁻¹ * P ⟨n, x * GroupOn.σ i * y⟩ - v * P ⟨n, x * (GroupOn.σ i)⁻¹ * y⟩ =
        a * P ⟨n, x * y⟩)
    (n : ℕ) (β : GroupOn n) :
    markovFamily hv hskein τ n (braid a 1 n β) = markovRescale τ v P n β :=
  skeinDescent_apply_of_map_σ a n (braid a 1 n) (braid_σ a 1) _ β

/-- A function on braids that is invariant under conjugation and under both stabilisations, has
the value `1` at the braid on one strand and satisfies the skein relation
`v⁻¹ P(x σᵢ y) - v P(x σᵢ⁻¹ y) = a P(x y)` defines, after rescaling, an Ocneanu trace with
parameter `τ`, where `τ (1 - v²) = a`. -/
theorem markovFamily_eq (hv : v ≠ 0) (ha : a ≠ 0) (hτ : τ * (1 - v ^ 2) = a)
    (hconj : ∀ n (α β : GroupOn n), P ⟨n, α * β * α⁻¹⟩ = P ⟨n, β⟩)
    (hstab : ∀ n (β : GroupOn (n + 1)),
      P ⟨n + 2, GroupOn.inclSucc (n + 1) β * GroupOn.σ (n := n + 2) (Fin.last n)⟩ =
        P ⟨n + 1, β⟩)
    (hstab' : ∀ n (β : GroupOn (n + 1)),
      P ⟨n + 2, GroupOn.inclSucc (n + 1) β * (GroupOn.σ (n := n + 2) (Fin.last n))⁻¹⟩ =
        P ⟨n + 1, β⟩)
    (hskein : ∀ n (x y : GroupOn n) (i : Fin (n - 1)),
      v⁻¹ * P ⟨n, x * GroupOn.σ i * y⟩ - v * P ⟨n, x * (GroupOn.σ i)⁻¹ * y⟩ =
        a * P ⟨n, x * y⟩)
    (hone : P ⟨1, 1⟩ = 1) :
    markovFamily hv hskein τ = Induced.family τ := by
  have hincl := mul_apply_inclSucc_of_skein hv ha hτ hstab hstab' hskein
  have hext : ∀ (n : ℕ) (f g : CatLib.HeckeAlgebra K a 1 n →ₗ[K] K),
      (∀ β : GroupOn n, f (braid a 1 n β) = g (braid a 1 n β)) → f = g :=
    fun n f g h => linearMap_ext_of_map_σ a n (braid a 1 n) (braid_σ a 1) h
  -- the values at the trivial braids
  have hunit : ∀ n, (v * τ) ^ n * P ⟨n + 1, 1⟩ = 1 := by
    intro n
    induction n with
    | zero => rw [pow_zero, one_mul, hone]
    | succ n ih =>
      have := hincl n 1
      rw [map_one] at this
      rw [pow_succ, mul_assoc, this, ih]
  -- the rescaled functions are class functions
  have hcomm : ∀ n (α β : GroupOn n),
      markovRescale τ v P n (α * β) = markovRescale τ v P n (β * α) := by
    intro n α β
    cases n with
    | zero => rfl
    | succ n =>
      have h1 := hconj (n + 1) α (β * α)
      rw [mul_assoc, mul_inv_cancel_right] at h1
      simp only [markovRescale, map_mul, h1, mul_comm]
  apply eq_family_of_markov_right
  · intro n
    rw [← map_one (braid a 1 n), markovFamily_braid]
    cases n with
    | zero => rfl
    | succ n =>
      simp only [markovRescale, map_one, toAdd_one, zpow_zero, inv_one, one_mul]
      exact hunit n
  · intro n x
    have h : (markovFamily hv hskein τ (n + 1)).comp (incl a 1 (Nat.le_succ n)).toLinearMap =
        markovFamily hv hskein τ n := by
      apply hext
      intro β
      rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, incl_braid, markovFamily_braid,
        markovFamily_braid]
      cases n with
      | zero =>
        have := ArtinBraid.subsingleton_of_le_one (n := 1) le_rfl
        rw [Subsingleton.elim (GroupOn.inclSucc 0 β) 1]
        simp only [markovRescale, map_one, toAdd_one, zpow_zero, inv_one, one_mul, pow_zero, hone]
      | succ n =>
        simp only [markovRescale, GroupOn.writhe_inclSucc]
        rw [pow_succ, mul_assoc, mul_assoc, hincl n β, ← mul_assoc]
    exact congrArg (fun f : CatLib.HeckeAlgebra K a 1 n →ₗ[K] K => f x) h
  · intro n x y
    apply map_mul_comm_of_map_σ a n (braid a 1 n) (braid_σ a 1)
    intro α β
    rw [markovFamily_braid, markovFamily_braid, hcomm]
  · intro n x
    have h : (markovFamily hv hskein τ (n + 2) ∘ₗ LinearMap.mulRight K
        (T a 1 (n := n + 2) (Fin.last n))).comp (incl a 1 (Nat.le_succ (n + 1))).toLinearMap =
        τ • markovFamily hv hskein τ (n + 1) := by
      apply hext
      intro β
      rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.smul_apply]
      show markovFamily hv hskein τ (n + 2) (incl a 1 (Nat.le_succ (n + 1))
        (braid a 1 (n + 1) β) * T a 1 (n := n + 2) (Fin.last n)) = _
      rw [incl_braid, ← braid_σ a 1, ← map_mul, markovFamily_braid,
        markovFamily_braid]
      simp only [markovRescale, GroupOn.toAdd_writhe_mul, GroupOn.writhe_inclSucc, GroupOn.toAdd_writhe_σ, hstab,
        zpow_add₀ hv, zpow_one, smul_eq_mul]
      field_simp
      ring
    exact congrArg (fun f : CatLib.HeckeAlgebra K a 1 (n + 1) →ₗ[K] K => f x) h

/-- **The normalised Ocneanu trace is the only Markov invariant with a skein relation.**  Let `P`
be a function on braids with any number of strands that is invariant under conjugation and under
both stabilisations, takes the value `1` at the braid on one strand and satisfies
`v⁻¹ P(x σᵢ y) - v P(x σᵢ⁻¹ y) = a P(x y)`.  If `τ (1 - v²) = a`, then on a braid `β` on `n + 1`
strands with exponent sum `e` it is `v ^ (e - n) * τ ^ (-n)` times the value at the image of `β`
in the Hecke algebra of the Ocneanu trace with parameter `τ`. -/
theorem eq_ocneanuTrace_of_skein_of_markov (hv : v ≠ 0) (ha : a ≠ 0) (hτ : τ * (1 - v ^ 2) = a)
    (hconj : ∀ n (α β : GroupOn n), P ⟨n, α * β * α⁻¹⟩ = P ⟨n, β⟩)
    (hstab : ∀ n (β : GroupOn (n + 1)),
      P ⟨n + 2, GroupOn.inclSucc (n + 1) β * GroupOn.σ (n := n + 2) (Fin.last n)⟩ =
        P ⟨n + 1, β⟩)
    (hstab' : ∀ n (β : GroupOn (n + 1)),
      P ⟨n + 2, GroupOn.inclSucc (n + 1) β * (GroupOn.σ (n := n + 2) (Fin.last n))⁻¹⟩ =
        P ⟨n + 1, β⟩)
    (hskein : ∀ n (x y : GroupOn n) (i : Fin (n - 1)),
      v⁻¹ * P ⟨n, x * GroupOn.σ i * y⟩ - v * P ⟨n, x * (GroupOn.σ i)⁻¹ * y⟩ =
        a * P ⟨n, x * y⟩)
    (hone : P ⟨1, 1⟩ = 1) (n : ℕ) (β : GroupOn (n + 1)) :
    P ⟨n + 1, β⟩ =
      v ^ (Multiplicative.toAdd (writhe (n + 1) β) - n) * (τ ^ n)⁻¹ *
        Induced.family τ (n + 1) (braid a 1 (n + 1) β) := by
  have hτ0 : τ ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hτ
    exact ha hτ.symm
  have e := markovFamily_eq hv ha hτ hconj hstab hstab' hskein hone
  rw [← e, markovFamily_braid]
  simp only [markovRescale, zpow_sub₀ hv, zpow_natCast, mul_pow]
  field_simp

/-- The same for a function that is constant on the classes of Markov equivalence. -/
theorem eq_ocneanuTrace_of_skein_of_markovEquiv (hv : v ≠ 0) (ha : a ≠ 0)
    (hτ : τ * (1 - v ^ 2) = a)
    (hM : ∀ x y : Σ n, GroupOn n, MarkovEquiv x y → P x = P y)
    (hskein : ∀ n (x y : GroupOn n) (i : Fin (n - 1)),
      v⁻¹ * P ⟨n, x * GroupOn.σ i * y⟩ - v * P ⟨n, x * (GroupOn.σ i)⁻¹ * y⟩ =
        a * P ⟨n, x * y⟩)
    (hone : P ⟨1, 1⟩ = 1) (n : ℕ) (β : GroupOn (n + 1)) :
    P ⟨n + 1, β⟩ =
      v ^ (Multiplicative.toAdd (writhe (n + 1) β) - n) * (τ ^ n)⁻¹ *
        Induced.family τ (n + 1) (braid a 1 (n + 1) β) :=
  eq_ocneanuTrace_of_skein_of_markov hv ha hτ
    (fun n α β => (hM ⟨n, β⟩ _ (Relation.EqvGen.rel _ _ (Or.inl
      ⟨α⁻¹, by simp⟩))).symm)
    (fun n β => (hM ⟨n + 1, β⟩ _ (Relation.EqvGen.rel _ _ (Or.inr
      (Or.inl ⟨Fin.last n, rfl, Or.inl rfl⟩)))).symm)
    (fun n β => (hM ⟨n + 1, β⟩ _ (Relation.EqvGen.rel _ _ (Or.inr
      (Or.inl ⟨Fin.last n, rfl, Or.inr rfl⟩)))).symm)
    hskein hone n β

end SkeinMarkov

end CatLib.HeckeAlgebra

namespace CatLib.HeckeAlgebra

section TraceEvaluation

attribute [local instance] invertibleOne

open GroupOn

variable {R : Type*} [CommRing R]

/-- One-sided Markov rule for the canonical Ocneanu trace. -/
theorem Induced.family_right (a b τ : R) (n : ℕ) (x : HeckeAlgebra R a b (n + 1)) :
    family τ (n + 2) (incl a b (Nat.le_succ (n + 1)) x * T a b (n := n + 2) (Fin.last n)) =
      τ * family τ (n + 1) x := by
  simpa using family_mid τ n x 1

/-- The Ocneanu trace composed with the braid representation in the normalization
`T - T⁻¹ = a`. -/
noncomputable def braidTrace (a τ : R) (n : ℕ) (β : GroupOn n) : R :=
  Induced.family τ n (braid a 1 n β)

/-- The trace is invariant under cyclic permutations of two factors. -/
theorem braidTrace_comm (a τ : R) (n : ℕ) (x y : GroupOn n) :
    braidTrace a τ n (x * y) = braidTrace a τ n (y * x) := by
  simp only [braidTrace, map_mul, Induced.family_comm τ n (braid a 1 n x)]

/-- The positive Markov factor is `τ`. -/
theorem braidTrace_stab (a τ : R) (n : ℕ) (β : GroupOn (n + 1)) :
    braidTrace a τ (n + 2) (inclSucc (n + 1) β * σ (n := n + 2) (Fin.last n)) =
      τ * braidTrace a τ (n + 1) β := by
  rw [braidTrace, map_mul, braid_σ, ← incl_braid, Induced.family_right]
  rfl

/-- The negative Markov factor is `τ - a`. -/
theorem braidTrace_stab_inv (a τ : R) (n : ℕ) (β : GroupOn (n + 1)) :
    braidTrace a τ (n + 2) (inclSucc (n + 1) β * (σ (n := n + 2) (Fin.last n))⁻¹) =
      (τ - a) * braidTrace a τ (n + 1) β := by
  rw [braidTrace, map_mul, σ, braid_generator_inv, invOf_one, one_smul,
    ← incl_braid, mul_sub, mul_smul_comm, mul_one, map_sub, map_smul,
    Induced.family_incl, Induced.family_right, sub_mul]
  rfl

/-- Multiplying by the writhe and loop factors gives an invariant of Markov classes.
This version of the construction works over a commutative ring. -/
theorem braidTrace_normalized_eq (a τ : R) (v : Rˣ) (δ : R) (hp : δ * τ = ((v⁻¹ : Rˣ) : R))
    (hm : δ * (τ - a) = (v : R)) {x y : Σ n, GroupOn n} (h : MarkovEquiv x y) :
    normalizedTrace v⁻¹ δ (braidTrace a τ) x.1 x.2 =
      normalizedTrace v⁻¹ δ (braidTrace a τ) y.1 y.2 := by
  refine normalizedTrace_eq_of_markovEquiv _ _ _ (braidTrace_comm a τ) ?_ ?_ h
  · intro n β
    rw [braidTrace_stab, ← mul_assoc, hp]
  · intro n β
    rw [braidTrace_stab_inv, ← mul_assoc, hm, inv_inv]

end TraceEvaluation

section Homfly

attribute [local instance] invertibleOne

open GroupOn

variable {K : Type*} [Field K] (a τ v : K)

/-- The normalization for the HOMFLY skein relation. -/
noncomputable def ocneanuInvariant (x : Σ n, GroupOn n) : K :=
  v ^ (toAdd (writhe x.1 x.2) - (x.1 - 1 : ℕ)) * (τ ^ (x.1 - 1))⁻¹ * braidTrace a τ x.1 x.2

@[simp] theorem ocneanuInvariant_one : ocneanuInvariant a τ v ⟨1, 1⟩ = 1 := by
  simp [ocneanuInvariant, braidTrace, Induced.family_one]

/-- The writhe normalization equals the loop normalization. -/
theorem ocneanuInvariant_eq_normalizedTrace (hv : v ≠ 0) (x : Σ n, GroupOn n) :
    ocneanuInvariant a τ v x =
      normalizedTrace (Units.mk0 v hv)⁻¹ (v * τ)⁻¹ (braidTrace a τ) x.1 x.2 := by
  simp only [ocneanuInvariant, normalizedTrace, Units.val_zpow_eq_zpow_val,
    Units.val_mk0, zpow_sub₀ hv, zpow_natCast, zpow_neg,
    inv_zpow, inv_inv, inv_pow, mul_pow, div_eq_mul_inv, mul_inv]
  ring

/-- The Ocneanu formula on braids is invariant under the two Markov moves. -/
theorem ocneanuInvariant_eq_of_markovEquiv (hv : v ≠ 0) (hτ : τ ≠ 0)
    (ha : τ * (1 - v ^ 2) = a) {x y : Σ n, GroupOn n} (h : MarkovEquiv x y) :
    ocneanuInvariant a τ v x = ocneanuInvariant a τ v y := by
  rw [ocneanuInvariant_eq_normalizedTrace _ _ _ hv, ocneanuInvariant_eq_normalizedTrace _ _ _ hv]
  refine braidTrace_normalized_eq a τ (Units.mk0 v hv) _ ?_ ?_ h
  · rw [Units.val_inv_eq_inv_val, Units.val_mk0]
    field_simp
  · rw [Units.val_mk0, ← ha]
    field_simp
    ring

/-- The HOMFLY skein relation on braids. -/
theorem ocneanuInvariant_skein (hv : v ≠ 0) (n : ℕ) (x y : GroupOn n) (i : Fin (n - 1)) :
    v⁻¹ * ocneanuInvariant a τ v ⟨n, x * σ i * y⟩ -
        v * ocneanuInvariant a τ v ⟨n, x * (σ i)⁻¹ * y⟩ =
      a * ocneanuInvariant a τ v ⟨n, x * y⟩ := by
  have h1 : braid a 1 n (x * (σ i)⁻¹ * y) =
      braid a 1 n (x * σ i * y) - a • braid a 1 n (x * y) := by
    simp only [map_mul, σ, braid_generator, braid_generator_inv, invOf_one,
      one_smul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one]
  simp only [ocneanuInvariant, braidTrace, h1, map_mul (writhe n), map_inv,
    writhe_σ, toAdd_mul, toAdd_inv, toAdd_ofAdd, map_sub, map_smul, smul_eq_mul,
    zpow_add₀ hv, zpow_sub₀ hv, zpow_neg, zpow_one, zpow_natCast]
  field_simp
  ring

end Homfly

end CatLib.HeckeAlgebra

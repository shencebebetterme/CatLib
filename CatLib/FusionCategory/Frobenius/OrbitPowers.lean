/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 11:13:03 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SeparableDigits
public import CatLib.FusionCategory.Frobenius.OrbitPairing

/-! # Generating the normalization by parameters and p-th powers -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Arrangement

open FreeAction

variable {R K G I : Type} [CommRing R] [Field K] [Group G]
    {p : ℕ} [Fact p.Prime] [CharP K p] {S D U : Subring K}

section
variable [MulSemiringAction G R] [Fintype I] {a b : I → R}

theorem pair_powers [CharP R p] (h : Pair G a b) :
    Pair G (fun i => (a i)^p) (fun i => (b i)^p) := by
  intro g
  have v := congrArg (frobenius R p) (h g)
  rw [map_sum] at v
  simp only [map_mul,frobenius_def] at v
  simp only [smul_pow']
  rw [v]
  split <;> simp [zero_pow (Fact.out : p.Prime).ne_zero]

theorem pair_sum [Fintype G] (h : Pair G a b) (x : R) :
    ∑ j, (∑ g : G, g • (b j * x)) * a j = x := by
  simp only [Finset.sum_mul,smul_mul']
  rw [Finset.sum_comm]
  have e (g : G) : ∑ j, g • b j * g • x * a j =
      (if g = 1 then 1 else 0) * g • x := by
    rw [← h g,Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [e]
  simp

end

/-- In a free finite action the p-th powers already admit a dual system. -/
theorem generated [Finite G] [MulSemiringAction G U] (free : Free G U)
    (inv : ∀ x : U, (∀ g : G, g • x = x) → x.val ∈ S)
    (power : ∀ u ∈ U, u^p ∈ S) : U ≤ S := by
  let _ := Fintype.ofFinite G
  have : CharP U p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr
    (Subtype.ext (CharP.cast_eq_zero K p))
  obtain ⟨J,inst,a,b,h⟩ := delta free
  intro z hz
  have eq := congrArg U.subtype
    (pair_sum (pair_powers (p := p) (show Pair G a b from h)) (⟨z,hz⟩ : U))
  rw [map_sum] at eq
  change U.subtype (⟨z,hz⟩ : U) ∈ S
  rw [← eq]
  exact S.sum_mem fun j _ => by
    rw [map_mul,map_pow]
    exact S.mul_mem (inv _ (sum_invariant _ _)) (power _ (a j).2)

omit [CharP K p] in
theorem Principal.by_powers {d : Kˣ} (h : Principal D U d) (sub : D ≤ S)
    (power : ∀ u ∈ U, u^p ∈ S) : U ≤ S := by
  apply h.contains sub
  obtain ⟨l,e⟩ := Nat.exists_eq_succ_of_ne_zero (Fact.out : p.Prime).ne_zero
  have z := S.mul_mem (S.pow_mem (sub h.mem) l) (power _ h.inv)
  rwa [e,pow_succ,← mul_assoc,← mul_pow,Units.mul_inv,one_pow,one_mul] at z

variable {J : Type} {k : Type} [Field k] [Algebra k K] [CharP k p] [PerfectRing k p]
    {z : J → K} {b : MvPolynomial J k}

omit [CharP K p] in
theorem Parameters.by_powers (h : Parameters (algebraMap k K) z D b)
    (co : ∀ j, z j ∈ S) (pow : ∀ d ∈ D, d^p ∈ S) : D ≤ S := by
  obtain ⟨_,_,t⟩ := h.unit
  apply t.by_powers (poly_le _ co) pow
  intro c
  obtain ⟨a,e⟩ := surjective_frobenius k p c
  rw [← e,frobenius_def,map_pow]
  exact pow _ (t.le (poly_scalar _ _ _))

variable [Fintype J] {L : IntermediateField k K}

omit [Fact p.Prime] [CharP K p] in
theorem coordinates_of_generation (mem : ∀ j, z j ∈ U) (ind : Independent p z U)
    (gen : ∀ S : Subring K, (∀ j, z j ∈ S) → (∀ u ∈ U, u^p ∈ S) → U ≤ S) :
    Coordinates p z U :=
  ⟨mem,ind,gen _ (fun j => Subring.subset_closure (.inl (mem_range_self j)))
    (fun u h => Subring.subset_closure (.inr ⟨u,h,rfl⟩))⟩

omit [CharP K p] in
theorem localize {d : Kˣ} (h : Principal D U d) (c : Coordinates p z D)
    (ind : Independent p z U) : Coordinates p z U := by
  apply coordinates_of_generation (fun j => h.le (c.mem j)) ind
  intro S co pow
  apply h.by_powers _ pow
  refine c.generate.trans (Subring.closure_le.mpr ?_)
  rintro _ (⟨j,rfl⟩|⟨a,m,rfl⟩)
  · exact co j
  exact pow _ (h.le m)

open IntermediateField

theorem Parameters.coordinates [Finite G] [MulSemiringAction G (normRing D L)]
    [Algebra (adjoin k (range z)) L] [IsScalarTower (adjoin k (range z)) L K]
    [FiniteDimensional (adjoin k (range z)) L] [Algebra.IsSeparable (adjoin k (range z)) L]
    (h : Parameters (algebraMap k K) z D b) (le : D ≤ L.toSubring)
    (free : Free G (normRing D L))
    (inv : ∀ x : normRing D L, (∀ g : G, g • x = x) → x.val ∈ adjoin k (range z)) :
    Coordinates p z (normRing D L) := by
  have ind : AlgebraicIndependent k z := h.inj
  refine coordinates_of_generation (fun j => norm_base le (h.le (poly_coord _ _ j)))
    (parameter_independent ind) (fun S co pow => ?_)
  have sub := h.by_powers co (p := p) fun d m => pow _ (norm_base le m)
  exact generated free (fun x hx => sub (h.normal.descends (inv x hx) x.2.2)) pow

end Arrangement

end CatLib.Frobenius.External.Companion.Specialization

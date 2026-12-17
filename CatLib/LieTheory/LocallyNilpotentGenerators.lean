/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 18:50:29 +08:00
-/
module

public import CatLib.LieTheory.LocallyNilpotentBasis
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Artinian.Module
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Tactic.LinearCombination

/-! # Local nilpotence on Lie generators

In characteristic zero the locally nilpotent elements of a representation
span a Lie subalgebra. The argument uses finite exponential polynomials on
individual vectors and does not assume a faithful or finite-dimensional module.
-/

@[expose] public section
namespace CatLib.LieTheory
open LieAlgebra LieModule Module Finset
open scoped Nat
attribute [local instance 100] LieRing.ofAssociativeRing

variable {K L M : Type*} [Field K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]

/-- Every vector is killed by some power of the action of `x`. -/
def LocallyNilpotentOn (K : Type*) [Field K] {L : Type*} [LieRing L] [LieAlgebra K L]
    (M : Type*) [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    (x : L) : Prop := ∀ v : M, ∃ d : ℕ, (toEnd K L M x ^ d) v = 0

private theorem no_surjective_part {X : End K M} (hx : ∀ v, ∃ n : ℕ, (X ^ n) v = 0)
    (S : Submodule K M) [FiniteDimensional K S]
    (into : ∀ v ∈ S, X v ∈ S) (onto : ∀ v ∈ S, ∃ u ∈ S, X u = v) :
    ∀ v ∈ S, v = 0 := by
  have inj : Function.Injective (X.restrict (p := S) into) := by
    apply LinearMap.injective_iff_surjective.mpr
    intro v
    obtain ⟨u, hu, eq⟩ := onto v v.property
    exact ⟨⟨u, hu⟩, Subtype.ext eq⟩
  intro v hv
  obtain ⟨n, hn⟩ := hx v
  induction n generalizing v with
  | zero => simpa using hn
  | succ n ih =>
    rw [pow_succ, End.mul_apply] at hn
    have e : X v = 0 := ih _ (into v hv) hn
    exact congrArg Subtype.val (inj (a₁ := ⟨v, hv⟩) (a₂ := 0) (Subtype.ext
      (show X v = X 0 by rw [e, map_zero])))

variable [FiniteDimensional K L]

/-- The stable range of `ad x` acts trivially, so the induced adjoint on
the image of the representation is nilpotent. -/
theorem LocallyNilpotentOn.ad_bound {x : L} (hx : LocallyNilpotentOn K M x) :
    ∃ r : ℕ, ∀ i ≥ r, ∀ y : L, ∀ v : M, ⁅(ad K L x ^ i) y, v⁆ = 0 := by
  let D := ad K L x
  obtain ⟨r, hr⟩ := Filter.eventually_atTop.mp (LinearMap.eventually_iInf_range_pow_eq D)
  let E := LinearMap.range (D ^ r)
  have stable : E = LinearMap.range (D ^ (r + 1)) := (hr _ le_rfl).symm.trans (hr _ (by omega))
  have dmem (z : L) (hz : z ∈ E) : D z ∈ E := by
    rw [stable, pow_succ']
    obtain ⟨a, rfl⟩ := hz
    exact ⟨a, rfl⟩
  have surj (z : L) (hz : z ∈ E) : ∃ u ∈ E, D u = z := by
    rw [stable, pow_succ'] at hz
    obtain ⟨a, rfl⟩ := hz
    exact ⟨(D ^ r) a, ⟨a, rfl⟩, rfl⟩
  have annihilate (v : M) : ∀ z ∈ E, ⁅z, v⁆ = 0 := by
    obtain ⟨n, hn⟩ := hx v
    induction n generalizing v with
    | zero =>
      have hv : v = 0 := by simpa using hn
      simp [hv]
    | succ n ih =>
      rw [pow_succ, End.mul_apply] at hn
      let A : E →ₗ[K] M := ((toEnd K L M).toLinearMap.flip v).comp E.subtype
      have step (z : E) : toEnd K L M x (A z) = A ⟨D z, dmem z z.property⟩ := by
        change ⁅x, ⁅(z : L), v⁆⁆ = ⁅⁅x, (z : L)⁆, v⁆
        rw [leibniz_lie, show ⁅(z : L), ⁅x, v⁆⁆ = 0 from ih _ hn z z.property, add_zero]
      have h0 := no_surjective_part hx (LinearMap.range A)
        (by rintro _ ⟨z, rfl⟩; exact ⟨_, (step z).symm⟩)
        (by
          rintro _ ⟨z, rfl⟩
          obtain ⟨u, hu, he⟩ := surj z z.property
          refine ⟨A ⟨u, hu⟩, ⟨_, rfl⟩, ?_⟩
          rw [step]
          exact congrArg A (Subtype.ext he))
      exact fun z hz => h0 _ ⟨⟨z, hz⟩, rfl⟩
  exact ⟨r, fun i hi y v => annihilate v _ (by
    rw [show E = LinearMap.range (D ^ i) from (hr _ le_rfl).symm.trans (hr i hi)]
    exact ⟨y, rfl⟩)⟩

variable [CharZero K]

/-- Exponential polynomial of `T` on `v`, through degree `n-1`. -/
private noncomputable def flow {E : Type*} [AddCommGroup E] [Module K E]
    (T : End K E) (n : ℕ) (t : K) (v : E) : E :=
  ∑ i ∈ range n, (t ^ i / (i ! : K)) • (T ^ i) v

private theorem coeff (t : K) (i j : ℕ) :
    (t ^ (i+j) / ((i+j)! : K)) * ((i+j).choose i : K) =
    t ^ i / (i ! : K) * (t ^ j / (j ! : K)) := by
  have h : ((i+j).choose i : K) * (i ! : K) * (j ! : K) = ((i+j)! : K) := by
    have eq := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right i j)
    rw [Nat.add_sub_cancel_left] at eq
    exact_mod_cast eq
  rw [pow_add]
  have nz (n : ℕ) : (n ! : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [div_mul_eq_mul_div, div_mul_div_comm, div_eq_div_iff (nz _) (mul_ne_zero (nz _) (nz _))]
  linear_combination t^i * t^j * h

omit [CharZero K] in
private theorem power_kills {T : End K M} {v : M} {n : ℕ} (h : (T ^ n) v = 0)
    {i : ℕ} (hi : n ≤ i) : (T ^ i) v = 0 := by
  rw [← Nat.sub_add_cancel hi, pow_add, End.mul_apply, h, map_zero]

omit [FiniteDimensional K L] in
/-- The Leibniz rule groups the iterates by total degree. Terms outside the
rectangle vanish by the adjoint bound and the nilpotence bound for `v`. -/
private theorem flow_lie {x y : L} {v : M} {r n : ℕ} (t : K)
    (hr : ∀ i ≥ r, ∀ z : L, ∀ u : M, ⁅(ad K L x ^ i) z, u⁆ = 0)
    (hn : (toEnd K L M x ^ n) v = 0) :
    ⁅flow (ad K L x) r t y, flow (toEnd K L M x) n t v⁆ =
      flow (toEnd K L M x) (r+n) t ⁅y, v⁆ := by
  let S := (range (r+n)).sigma (fun a => antidiagonal a)
  let good := fun p : Σ _ : ℕ, ℕ × ℕ => p.2.1 < r ∧ p.2.2 < n
  rw [flow, flow, flow, sum_lie]
  simp only [lie_sum, smul_lie, lie_smul, smul_smul,
    toEnd_pow_lie, Finset.smul_sum]
  rw [← sum_product', sum_sigma']
  refine Eq.trans ?_ (sum_subset (filter_subset good S) ?_)
  · refine sum_bij' (fun p _ => ⟨p.1 + p.2, p⟩) (fun p _ => p.2) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨i,j⟩ h
      simp only [mem_product, mem_range] at h
      simp [S, good, h.1, h.2, Nat.add_lt_add h.1 h.2]
    · rintro ⟨a,i,j⟩ h
      exact mem_product.mpr ⟨mem_range.mpr (mem_filter.mp h).2.1,
        mem_range.mpr (mem_filter.mp h).2.2⟩
    · intros; rfl
    · rintro ⟨a,i,j⟩ h
      have e : i + j = a := mem_antidiagonal.mp (mem_sigma.mp (mem_filter.mp h).1).2
      subst a
      rfl
    · rintro ⟨i,j⟩ _
      simp only [← Nat.cast_smul_eq_nsmul K, smul_smul, coeff]
      rw [mul_comm]
  · rintro ⟨a,i,j⟩ h hbad
    have hne : ¬ (i < r ∧ j < n) := fun he => hbad (mem_filter.mpr ⟨h, he⟩)
    by_cases hi : i < r
    · simp [power_kills hn (show n ≤ j by omega)]
    · simp [hr i (by omega)]

omit [FiniteDimensional K L] [CharZero K] in
private theorem sum_bound {x y : L} {v : M} {r n : ℕ}
    (hr : ∀ i ≥ r, ∀ z : L, ∀ u : M, ⁅(ad K L x ^ i) z, u⁆ = 0)
    (hn : (toEnd K L M x ^ n) v = 0) :
    (toEnd K L M x ^ (r+n)) ⁅y, v⁆ = 0 := by
  rw [toEnd_pow_lie]
  refine sum_eq_zero fun ⟨i,j⟩ hij => ?_
  have h : i + j = r + n := mem_antidiagonal.mp hij
  by_cases hi : i < r
  · simp [power_kills hn (show n ≤ j by omega)]
  · simp [hr i (by omega)]

omit [FiniteDimensional K L] in
private theorem transport_nil {x y : L} {r : ℕ}
    (hr : ∀ i ≥ r, ∀ z : L, ∀ u : M, ⁅(ad K L x ^ i) z, u⁆ = 0)
    (t : K) {v : M} {m n : ℕ} (hn : (toEnd K L M x ^ n) v = 0)
    (hm : (toEnd K L M y ^ m) v = 0) :
    (toEnd K L M (flow (ad K L x) r t y) ^ m) (flow (toEnd K L M x) n t v) = 0 := by
  induction m generalizing v n with
  | zero =>
    have hv : v = 0 := by simpa using hm
    simp [hv, flow]
  | succ m ih =>
    rw [pow_succ, End.mul_apply] at hm ⊢
    rw [toEnd_apply_apply, flow_lie t hr hn]
    exact ih (sum_bound hr hn) hm

omit [FiniteDimensional K L] in
/-- Exponentiating the adjoint of `x`, truncated beyond its action on the
image, takes a locally nilpotent `y` to another locally nilpotent element. -/
private theorem flow_nil {x y : L} {r : ℕ} (hx : LocallyNilpotentOn K M x)
    (hy : LocallyNilpotentOn K M y)
    (hr : ∀ i ≥ r, ∀ z : L, ∀ u : M, ⁅(ad K L x ^ i) z, u⁆ = 0)
    (t : K) : LocallyNilpotentOn K M (flow (ad K L x) r t y) := by
  let Y := toEnd K L M (flow (ad K L x) r t y)
  let S := Y.maxGenEigenspace 0
  have mem (v : M) : v ∈ S ↔ ∃ d : ℕ, (Y ^ d) v = 0 := by
    simp [S, End.mem_maxGenEigenspace]
  intro v
  apply (mem v).mp
  obtain ⟨n, hn⟩ := hx v
  let X := toEnd K L M x
  induction n generalizing v with
  | zero =>
    have hv : v = 0 := by simpa using hn
    rw [hv]
    exact S.zero_mem
  | succ n ih =>
    obtain ⟨m, hm⟩ := hy v
    have hflow : flow X (n+1) t v ∈ S := (mem _).mpr ⟨m, transport_nil hr t hn hm⟩
    rw [flow, sum_range_succ'] at hflow
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, End.one_apply,
      one_smul] at hflow
    refine (S.add_mem_iff_right ?_).mp hflow
    exact S.sum_mem fun i _ => S.smul_mem _ (ih _ (by
      change (X ^ n) ((X ^ (i+1)) v) = 0
      rw [← End.mul_apply, ← pow_add]
      exact power_kills hn (by omega)))

/-- The linear term of the conjugated operator, extracted by Vandermonde
interpolation, puts the bracket in the span of locally nilpotent elements. -/
theorem LocallyNilpotentOn.lie_mem_span {x y : L} (hx : LocallyNilpotentOn K M x)
    (hy : LocallyNilpotentOn K M y) :
    ⁅x,y⁆ ∈ Submodule.span K {z : L | LocallyNilpotentOn K M z} := by
  obtain ⟨r, hr⟩ := hx.ad_bound
  by_contra hn
  obtain ⟨f, hne, hf⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  let c : Fin (r+2) → K := fun i => f ((ad K L x ^ (i : ℕ)) y) / ((i : ℕ)! : K)
  have hv : c = 0 := by
    apply Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero
      (f := fun j => ((j : ℕ) : K)) (fun i j he => Fin.ext (Nat.cast_injective he))
    intro j
    let t : K := ((j : ℕ) : K)
    have h0 : f (flow (ad K L x) (r+2) t y) = 0 := by
      rw [← Submodule.mem_bot K, ← hf]
      exact ⟨_, Submodule.subset_span (flow_nil hx hy
        (fun i (hi : r+2 ≤ i) => hr i (by omega)) t), rfl⟩
    rw [flow, map_sum, ← Fin.sum_univ_eq_sum_range] at h0
    simp only [map_smul, smul_eq_mul] at h0
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h0
    dsimp [c, t]
    ring
  have one := congrFun hv ⟨1, by omega⟩
  exact hne (by simpa [c] using one)

/-- The linear span of locally nilpotent elements contains every bracket
expression in such elements. Thus Lie generation suffices to span `L`. -/
theorem span_locallyNilpotent_eq_top {s : Set L}
    (gen : LieSubalgebra.lieSpan K L s = ⊤)
    (nil : ∀ x ∈ s, LocallyNilpotentOn K M x) :
    Submodule.span K {z : L | LocallyNilpotentOn K M z} = ⊤ := by
  let S := Submodule.span K {z : L | LocallyNilpotentOn K M z}
  have closed (x : L) (hx : x ∈ S) (y : L) (hy : y ∈ S) : ⁅x,y⁆ ∈ S := by
    induction hx using Submodule.span_induction with
    | mem a ha =>
      induction hy using Submodule.span_induction with
      | mem b hb => exact LocallyNilpotentOn.lie_mem_span ha hb
      | zero => simp [S]
      | add u v _ _ hu hv => rw [lie_add]; exact S.add_mem hu hv
      | smul k b _ hb => rw [lie_smul]; exact S.smul_mem _ hb
    | zero => simp [S]
    | add u v _ _ hu hv => rw [add_lie]; exact S.add_mem hu hv
    | smul k a _ ha => rw [smul_lie]; exact S.smul_mem _ ha
  let H : LieSubalgebra K L := { S with lie_mem' := fun hx hy => closed _ hx _ hy }
  have h : LieSubalgebra.lieSpan K L s ≤ H := LieSubalgebra.lieSpan_le.mpr
    (fun x hx => Submodule.subset_span (nil x hx))
  rw [gen] at h
  exact top_unique fun x _ => h (LieSubalgebra.mem_top x)

/-- Bakalov–Kirillov 7.3.7. A finite-dimensional Lie algebra over a field of
characteristic zero acts on a finitely generated module `M`. If every member
of a set `s` of Lie generators acts locally nilpotently, `M` is finite-dimensional. -/
theorem finiteDimensional_of_locallyNilpotent_generators {s : Set L}
    (gen : LieSubalgebra.lieSpan K L s = ⊤)
    (nil : ∀ x ∈ s, LocallyNilpotentOn K M x)
    (v : Set M) (hv : v.Finite) (hvgen : LieSubmodule.lieSpan K L v = ⊤) :
    FiniteDimensional K M := by
  classical
  obtain ⟨b, hb, hspan, hlin⟩ := exists_linearIndependent K {z : L | LocallyNilpotentOn K M z}
  have htop : ⊤ ≤ Submodule.span K (Set.range (Subtype.val : b → L)) := by
    rw [Subtype.range_coe, hspan, span_locallyNilpotent_eq_top gen nil]
  let := hlin.finite
  let := Fintype.ofFinite b
  let e := Fintype.equivFin b
  refine finiteDimensional_of_locallyNilpotent_basis ((Basis.mk hlin htop).reindex e) ?_
    v hv hvgen
  intro i
  rw [Basis.reindex_apply, Basis.mk_apply]
  exact hb (e.symm i).property

end CatLib.LieTheory

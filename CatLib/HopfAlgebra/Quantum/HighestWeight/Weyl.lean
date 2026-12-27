/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.HopfAlgebra.Quantum.Cartan.WeylFacts
public import CatLib.HopfAlgebra.Quantum.HighestWeight.Inversion
public import CatLib.HopfAlgebra.Quantum.HighestWeight.ReducedVerma

@[expose] public section
namespace CatLib

noncomputable section

namespace QuantumGroup

open Triangular

/-- Rank and nullity of the restriction of a linear map to a finite-dimensional subspace. -/
theorem finrank_range_domRestrict_add_finrank_ker {k : Type*} [Field k] {M V : Type*}
    [AddCommGroup M] [Module k M] [AddCommGroup V] [Module k V] (φ : M →ₗ[k] V)
    (p : Submodule k M) [FiniteDimensional k p] :
    Module.finrank k (LinearMap.range (φ.domRestrict p)) +
        Module.finrank k (LinearMap.ker (φ.domRestrict p)) = Module.finrank k p :=
  LinearMap.finrank_range_add_finrank_ker (φ.domRestrict p)

section Multiplicities

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [Field k] {P : Datum k I}

  {V : Type*} [AddCommGroup V] [Module k V] [Module (P.rootLattice.AlgebraOf) V]
  [IsScalarTower k (P.rootLattice.AlgebraOf) V]
  {V' : Type*} [AddCommGroup V'] [Module k V'] [Module (P.rootLattice.AlgebraOf) V']
  [IsScalarTower k (P.rootLattice.AlgebraOf) V']

/-- In a highest weight module the weight space of weight `y - ν` is the image of the words of
weight `ν`. -/
theorem LatticeDatum.weightSpace_eq_range_evalVec (hC : P.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → P.q ^ n ≠ 1) {y : I → ℤ} {v : V}
    (hv : v ∈ weightSpace P.rootLattice V (P.weight y))
    (hE : ∀ i, P.rootLattice.raising i • v = 0)
    (hspan : Submodule.span (P.rootLattice.AlgebraOf) {v} = ⊤) (ν : Multiset I) :
    weightSpace P.rootLattice V
        (P.weight (y - P.toWeight fun i => (ν.count i : ℤ))) =
      LinearMap.range ((LatticeDatum.evalVec P.rootLattice v).domRestrict (Words.wt k ν)) := by
  ext m
  rw [LatticeDatum.mem_weightSpace_iff_exists_wt hC hq hv hE hspan ν m, LinearMap.mem_range]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  · rintro ⟨x, rfl⟩
    exact ⟨x, x.2, rfl⟩

/-- Two highest weight modules in which exactly the radical of the form kills the generator
have the same weight multiplicities, up to the shift of the highest weights. -/
theorem finrank_weightSpace_eq_of_radical (hC : P.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → P.q ^ n ≠ 1) {y y' : I → ℤ} {v : V} {v' : V'}
    (hv : v ∈ weightSpace P.rootLattice V (P.weight y))
    (hE : ∀ i, P.rootLattice.raising i • v = 0)
    (hspan : Submodule.span (P.rootLattice.AlgebraOf) {v} = ⊤)
    (hker : ∀ x, LatticeDatum.evalVec P.rootLattice v x = 0 ↔ x ∈ Words.radical P.q P.toCartanDatum)
    (hv' : v' ∈ weightSpace P.rootLattice V' (P.weight y'))
    (hE' : ∀ i, P.rootLattice.raising i • v' = 0)
    (hspan' : Submodule.span (P.rootLattice.AlgebraOf) {v'} = ⊤)
    (hker' : ∀ x, LatticeDatum.evalVec P.rootLattice v' x = 0 ↔ x ∈ Words.radical P.q P.toCartanDatum)
    (z : I → ℤ) :
    Module.finrank k (weightSpace P.rootLattice V (P.weight (y + z))) =
      Module.finrank k (weightSpace P.rootLattice V' (P.weight (y' + z))) := by
  by_cases h : ∃ ν : Multiset I, z = -P.toWeight fun i => (ν.count i : ℤ)
  · obtain ⟨ν, rfl⟩ := h
    have hfd := Words.finiteDimensional_wt (k := k) ν
    rw [← sub_eq_add_neg, ← sub_eq_add_neg, LatticeDatum.weightSpace_eq_range_evalVec hC hq hv hE hspan,
      LatticeDatum.weightSpace_eq_range_evalVec hC hq hv' hE' hspan']
    have h1 := finrank_range_domRestrict_add_finrank_ker
      (LatticeDatum.evalVec P.rootLattice v) (Words.wt k ν)
    have h2 := finrank_range_domRestrict_add_finrank_ker
      (LatticeDatum.evalVec P.rootLattice v') (Words.wt k ν)
    have hk : LinearMap.ker ((LatticeDatum.evalVec P.rootLattice v).domRestrict
        (Words.wt k ν)) = LinearMap.ker ((LatticeDatum.evalVec P.rootLattice v').domRestrict
        (Words.wt k ν)) := by
      ext x
      rw [LinearMap.mem_ker, LinearMap.mem_ker, LinearMap.domRestrict_apply,
        LinearMap.domRestrict_apply, hker, hker']
    rw [hk] at h1
    omega
  · have hb : weightSpace P.rootLattice V (P.weight (y + z)) = ⊥ := by
      by_contra hne
      obtain ⟨ν, hν⟩ := LatticeDatum.exists_of_weightSpace_ne_bot hq hv hE hspan hne
      exact h ⟨ν, add_left_cancel (hν.trans (sub_eq_add_neg _ _))⟩
    have hb' : weightSpace P.rootLattice V' (P.weight (y' + z)) = ⊥ := by
      by_contra hne
      obtain ⟨ν, hν⟩ := LatticeDatum.exists_of_weightSpace_ne_bot hq hv' hE' hspan' hne
      exact h ⟨ν, add_left_cancel (hν.trans (sub_eq_add_neg _ _))⟩
    rw [hb, hb']
    simp

end Multiplicities

section Partition

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [Field k] (P : Datum k I)

/-- The reduced Kostant function: the weight multiplicities of the reduced Verma module of
highest weight zero. -/
def reducedPartition (z : I → ℤ) : ℤ :=
  (Module.finrank k (weightSpace P.rootLattice
    (ReducedVerma P.rootLattice (P.weight 0)) (P.weight z)) : ℤ)

variable {P}

/-- The weight multiplicities of the reduced Verma module of highest weight `y` are those of
the reduced Verma module of highest weight zero, shifted by `y`. -/
theorem finrank_weightSpace_reducedVerma (hC : P.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → P.q ^ n ≠ 1) (y z : I → ℤ) :
    (Module.finrank k (weightSpace P.rootLattice
      (ReducedVerma P.rootLattice (P.weight y)) (P.weight z)) : ℤ) =
      reducedPartition P (z - y) := by
  have h := finrank_weightSpace_eq_of_radical hC hq
    (reducedVac_mem_weightSpace P.rootLattice (P.weight y))
    (E_smul_reducedVac P.rootLattice (P.weight y))
    (span_reducedVac P.rootLattice (P.weight y))
    (evalVec_reducedVac_eq_zero_iff hq (LatticeDatum.exists_weight_root_ne_zero P))
    (reducedVac_mem_weightSpace P.rootLattice (P.weight 0))
    (E_smul_reducedVac P.rootLattice (P.weight 0))
    (span_reducedVac P.rootLattice (P.weight 0))
    (evalVec_reducedVac_eq_zero_iff hq (LatticeDatum.exists_weight_root_ne_zero P)) (z - y)
  rw [add_sub_cancel, zero_add] at h
  rw [reducedPartition, h]

/-- The reduced Kostant function takes the value one at zero. -/
theorem reducedPartition_zero (hC : P.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → P.q ^ n ≠ 1) :
    reducedPartition P 0 = 1 := by
  rw [reducedPartition, LatticeDatum.weightSpace_highest_eq_span hC hq
    (reducedVac_mem_weightSpace P.rootLattice (P.weight 0))
    (E_smul_reducedVac P.rootLattice (P.weight 0))
    (span_reducedVac P.rootLattice (P.weight 0)),
    finrank_span_singleton (reducedVac_ne_zero hq (LatticeDatum.exists_weight_root_ne_zero P))]
  rfl

/-- The reduced Kostant function is supported on the nonpositive part of the root lattice. -/
theorem exists_of_reducedPartition_ne_zero (hq : ∀ n : ℕ, n ≠ 0 → P.q ^ n ≠ 1) {z : I → ℤ}
    (h : reducedPartition P z ≠ 0) : ∃ ν : I → ℤ, 0 ≤ ν ∧ z = -P.toWeight ν := by
  have hne : weightSpace P.rootLattice
      (ReducedVerma P.rootLattice (P.weight 0)) (P.weight z) ≠ ⊥ := by
    intro hb
    apply h
    rw [reducedPartition, hb]
    simp
  obtain ⟨ν, hν⟩ := LatticeDatum.exists_of_weightSpace_ne_bot hq
    (reducedVac_mem_weightSpace P.rootLattice (P.weight 0))
    (E_smul_reducedVac P.rootLattice (P.weight 0))
    (span_reducedVac P.rootLattice (P.weight 0)) hne
  refine ⟨fun i => (ν.count i : ℤ), fun i => Int.natCast_nonneg _, ?_⟩
  rw [hν, zero_sub]

/-- The reduced Verma module of highest weight `y` belongs to the class of modules of the Kac
induction, for any finite set `T` containing the weights `y - ν` with `ν ≥ 0` and
`defect (y + ρ) ν = 0`. -/
theorem isKacModule_reducedVerma (hC : P.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → P.q ^ n ≠ 1)
    (y : I → ℤ) (T : Finset (I → ℤ))
    (hT : ∀ ν : I → ℤ, 0 ≤ ν → P.defect (y + P.rho) ν = 0 → y - P.toWeight ν ∈ T) :
    IsKacModule P y T (ReducedVerma P.rootLattice (P.weight y)) where
  iSup_eq_top := LatticeDatum.iSup_weightSpace_of_span
    (reducedVac_mem_weightSpace P.rootLattice (P.weight y))
    (E_smul_reducedVac P.rootLattice (P.weight y))
    (span_reducedVac P.rootLattice (P.weight y))
  finite := fun z => LatticeDatum.finiteDimensional_weightSpace_of_span hC hq
    (reducedVac_mem_weightSpace P.rootLattice (P.weight y))
    (E_smul_reducedVac P.rootLattice (P.weight y))
    (span_reducedVac P.rootLattice (P.weight y)) _
  mem_of_primitive := by
    intro A z v hvA hv hEv
    obtain ⟨ν, hν, rfl, hd⟩ := LatticeDatum.defect_eq_zero_of_primitive hC hq
      (reducedVac_mem_weightSpace P.rootLattice (P.weight y))
      (E_smul_reducedVac P.rootLattice (P.weight y))
      (span_reducedVac P.rootLattice (P.weight y))
      (fun x hx => (evalVec_reducedVac_eq_zero_iff hq
        (LatticeDatum.exists_weight_root_ne_zero P) x).mpr hx) A hvA hv hEv
    exact hT ν hν hd

/-- The character of the reduced Verma module of highest weight `y` is a finite combination,
with nonnegative integer coefficients, of the characters of the simple modules of highest
weights `y - ν` with `ν ≥ 0` and `defect (y + ρ) ν = 0`. -/
theorem exists_reducedPartition_eq_sum (hC : P.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → P.q ^ n ≠ 1)
    (y : I → ℤ) :
    ∃ (T : Finset (I → ℤ)) (a : (I → ℤ) → ℤ),
      (∀ y' ∈ T, ∃ ν : I → ℤ, 0 ≤ ν ∧ y' = y - P.toWeight ν ∧ P.defect (y + P.rho) ν = 0) ∧
      ∀ z, reducedPartition P (z - y) = ∑ y' ∈ T, a y' *
        (Module.finrank k (weightSpace P.rootLattice
          (SimpleModule P.rootLattice (P.weight y')) (P.weight z)) : ℤ) := by
  classical
  have hfin := hC.finite_setOf_defect_eq (y + P.rho) 0
  let T : Finset (I → ℤ) :=
    (hfin.toFinset.filter fun ν => 0 ≤ ν).image fun ν => y - P.toWeight ν
  have hT : ∀ ν : I → ℤ, 0 ≤ ν → P.defect (y + P.rho) ν = 0 → y - P.toWeight ν ∈ T := by
    intro ν hν hd
    refine Finset.mem_image.mpr ⟨ν, Finset.mem_filter.mpr ⟨?_, hν⟩, rfl⟩
    rw [Set.Finite.mem_toFinset]
    exact hd
  obtain ⟨a, ha⟩ := (isKacModule_reducedVerma hC hq y T hT).exists_multiplicities hC hq
  refine ⟨T, fun y' => (a y' : ℤ), ?_, fun z => ?_⟩
  · intro y' hy'
    obtain ⟨ν, hν, rfl⟩ := Finset.mem_image.mp hy'
    rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hν
    exact ⟨ν, hν.2, rfl, hν.1⟩
  · rw [← finrank_weightSpace_reducedVerma hC hq y z, ha z]
    push_cast
    rfl

end Partition

section Parabolic

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [Field k] {P : Datum k I}

omit [Fintype I] [DecidableEq I] in
/-- If `P.q` is not a root of unity, the sums `∑ s < n, P.q ^ ((i · i) s)` with `n ≥ 1` do not
vanish. -/
theorem Words.sum_zpow_pairing_ne_zero (hq : ∀ n : ℕ, n ≠ 0 → P.q ^ n ≠ 1) (i : I) (n : ℕ)
    (hn : n ≠ 0) :
    ∑ s ∈ Finset.range n, ((P.q ^ (P.pairing i i * (s : ℤ)) : kˣ) : k) ≠ 0 := by
  have hpair : P.pairing i i = ((2 * P.d i : ℕ) : ℤ) := by
    rw [CartanDatum.pairing, P.diag]
    push_cast
    ring
  have hterm : ∀ s : ℕ, ((P.q ^ (P.pairing i i * (s : ℤ)) : kˣ) : k) =
      (((P.q ^ (2 * P.d i) : kˣ) : k)) ^ s := by
    intro s
    rw [hpair, ← Units.val_pow_eq_pow_val, ← pow_mul, ← zpow_natCast P.q (2 * P.d i * s)]
    push_cast
    rfl
  have h2d : 2 * P.d i ≠ 0 := Nat.mul_ne_zero two_ne_zero (P.pos i).ne'
  have h1 : ((P.q ^ (2 * P.d i) : kˣ) : k) ≠ 1 := by
    intro h
    exact hq _ h2d (Units.ext h)
  rw [Finset.sum_congr rfl fun s _ => hterm s, geom_sum_eq h1]
  refine div_ne_zero ?_ (sub_ne_zero.mpr h1)
  rw [sub_ne_zero, ← Units.val_pow_eq_pow_val, ← pow_mul]
  intro h
  exact hq _ (Nat.mul_ne_zero h2d hn) (Units.ext h)

/-- The generator of a cyclic submodule generates it as a module of its own. -/
theorem span_singleton_subtype_eq_top {A M : Type*} [Ring A] [AddCommGroup M] [Module A M]
    (w : M) :
    Submodule.span A {(⟨w, Submodule.subset_span rfl⟩ : Submodule.span A {w})} = ⊤ := by
  apply Submodule.map_injective_of_injective (Submodule.span A {w}).subtype_injective
  rw [Submodule.map_span, Set.image_singleton, Submodule.map_subtype_top]
  rfl

/-- The function `z ↦ P(z) - P(z + α_i)`, where `P` is the reduced Kostant function, is
invariant under the simple reflection `s_i`: it is the character of the quotient of the reduced
Verma module of highest weight zero by the submodule generated by `F i` applied to the
generator, on which `E i` and `F i` are locally nilpotent. -/
theorem reducedPartition_sub_reflect (hC : P.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → P.q ^ n ≠ 1)
    (i : I) (z : I → ℤ) :
    reducedPartition P (P.simpleReflection i z) -
        reducedPartition P (P.simpleReflection i z + P.simpleRoot i) =
      reducedPartition P z - reducedPartition P (z + P.simpleRoot i) := by
  have hv := reducedVac_mem_weightSpace P.rootLattice (P.weight 0)
  have hE := E_smul_reducedVac P.rootLattice (P.weight 0)
  have hspan := span_reducedVac P.rootLattice (P.weight 0)
  have hker := evalVec_reducedVac_eq_zero_iff (wt := P.weight 0) hq
    (LatticeDatum.exists_weight_root_ne_zero P)
  -- the submodule generated by `F i • v`
  have hvN : (⟨P.rootLattice.lowering i •
      reducedVac P.rootLattice (P.weight 0), Submodule.subset_span rfl⟩ :
      Submodule.span (P.rootLattice.AlgebraOf)
        {P.rootLattice.lowering i •
          reducedVac P.rootLattice (P.weight 0)}) ∈
      weightSpace P.rootLattice _ (P.weight (-P.simpleRoot i)) := by
    rw [mem_weightSpace_submodule]
    have h := LatticeDatum.F_pow_smul_mem_weightSpace hv i 1
    rw [pow_one, one_smul, LatticeDatum.rootLattice_pairing, ← CartanDatum.weight_sub,
      zero_sub] at h
    exact h
  have hEN : ∀ j, P.rootLattice.raising j •
      (⟨P.rootLattice.lowering i •
        reducedVac P.rootLattice (P.weight 0), Submodule.subset_span rfl⟩ :
      Submodule.span (P.rootLattice.AlgebraOf)
        {P.rootLattice.lowering i •
          reducedVac P.rootLattice (P.weight 0)}) = 0 := by
    intro j
    apply Subtype.ext
    have h := E_smul_F_pow_smul_eq_zero hv hE (i := i) (n := 0) (by simp) j
    rw [zero_add, pow_one] at h
    exact h
  have hkerN : ∀ x, LatticeDatum.evalVec P.rootLattice
      (⟨P.rootLattice.lowering i •
        reducedVac P.rootLattice (P.weight 0), Submodule.subset_span rfl⟩ :
      Submodule.span (P.rootLattice.AlgebraOf)
        {P.rootLattice.lowering i •
          reducedVac P.rootLattice (P.weight 0)}) x = 0 ↔
      x ∈ Words.radical P.q P.toCartanDatum := by
    intro x
    rw [← Submodule.coe_eq_zero, LatticeDatum.evalVec_apply, Submodule.coe_smul, ← LatticeDatum.evalVec_apply,
      LatticeDatum.evalVec_F_smul, hker]
    exact ⟨Words.mem_radical_of_snocR_mem P.q P.toCartanDatum i (Words.cst_ne_zero hq i)
      (Words.sum_zpow_pairing_ne_zero hq i), Words.snocR_mem_radical P.q P.toCartanDatum i⟩
  have hN : ∀ z : I → ℤ, (Module.finrank k (weightSpace P.rootLattice
      (Submodule.span (P.rootLattice.AlgebraOf)
        {P.rootLattice.lowering i •
          reducedVac P.rootLattice (P.weight 0)}) (P.weight z)) : ℤ) =
      reducedPartition P (z + P.simpleRoot i) := by
    intro z
    have h := finrank_weightSpace_eq_of_radical hC hq hvN hEN
      (span_singleton_subtype_eq_top _) hkerN hv hE hspan hker (z + P.simpleRoot i)
    rw [neg_add_cancel_comm_assoc, zero_add] at h
    rw [reducedPartition, h]
  -- additivity
  have hQ : ∀ z : I → ℤ, (Module.finrank k (weightSpace P.rootLattice
      (ReducedVerma P.rootLattice (P.weight 0) ⧸
        Submodule.span (P.rootLattice.AlgebraOf)
          {P.rootLattice.lowering i •
            reducedVac P.rootLattice (P.weight 0)}) (P.weight z)) : ℤ) =
      reducedPartition P z - reducedPartition P (z + P.simpleRoot i) := by
    intro z
    have hfd := LatticeDatum.finiteDimensional_weightSpace_of_span hC hq hv hE hspan (P.weight z)
    have h := finrank_weightSpace_eq_add hq (LatticeDatum.iSup_weightSpace_of_span hv hE hspan)
      (Submodule.span (P.rootLattice.AlgebraOf)
        {P.rootLattice.lowering i •
          reducedVac P.rootLattice (P.weight 0)}) (P.weight z)
    rw [← hN z, reducedPartition, h]
    push_cast
    ring
  -- local nilpotency on the quotient
  have hvQ := map_mem_weightSpace (Submodule.span (P.rootLattice.AlgebraOf)
    {P.rootLattice.lowering i •
      reducedVac P.rootLattice (P.weight 0)}).mkQ hv
  have hEQ : ∀ j, P.rootLattice.raising j •
      (Submodule.span (P.rootLattice.AlgebraOf)
        {P.rootLattice.lowering i •
          reducedVac P.rootLattice (P.weight 0)}).mkQ
        (reducedVac P.rootLattice (P.weight 0)) = 0 := by
    intro j
    rw [← map_smul, hE j, map_zero]
  have hspanQ : Submodule.span (P.rootLattice.AlgebraOf)
      {(Submodule.span (P.rootLattice.AlgebraOf)
        {P.rootLattice.lowering i •
          reducedVac P.rootLattice (P.weight 0)}).mkQ
        (reducedVac P.rootLattice (P.weight 0))} = ⊤ := by
    have h := congrArg (Submodule.map (Submodule.span (P.rootLattice.AlgebraOf)
      {P.rootLattice.lowering i •
        reducedVac P.rootLattice (P.weight 0)}).mkQ) hspan
    rw [Submodule.map_span, Set.image_singleton, Submodule.map_top,
      Submodule.range_mkQ] at h
    exact h
  have hFnil := LatticeDatum.nilF_eq_top_of_span hvQ hEQ hspanQ (i := i) (by
    refine LatticeDatum.mem_nilF.mpr ⟨1, ?_⟩
    rw [pow_one, ← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.subset_span rfl)
  have hEnil := LatticeDatum.nilE_eq_top_of_span hvQ hEQ hspanQ i
  have hrefl := LatticeDatum.finrank_weightSpace_simpleReflection hq i hEnil hFnil z
  rw [← hQ, ← hQ, hrefl]

end Parabolic

section Character

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [Field k] {P : Datum k I}

/-- The elements of the Weyl group of a Cartan datum of finite type lower the dominant weights:
the weights of the simple modules of the quantum group at a generic parameter are stable under
the Weyl group and lie below the highest weight. -/
theorem Datum.weylLowers (P : Datum k I) (hC : P.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → P.q ^ n ≠ 1) : P.WeylLowers := by
  refine CartanDatum.weylLowers_of_invariant fun x hx =>
    ⟨fun z => (Module.finrank k (weightSpace P.rootLattice
      (SimpleModule P.rootLattice (P.weight x)) (P.weight z)) : ℤ), ?_, ?_, ?_⟩
  · dsimp only
    rw [finrank_weightSpace_simpleModule_self hC hq x]
    norm_num
  · intro i z
    dsimp only
    rw [finrank_weightSpace_simpleModule_reflect hq hx i z]
  · intro z hz
    dsimp only at hz
    exact exists_of_finrank_weightSpace_simpleModule_ne_zero hq (by exact_mod_cast hz)

/-- The simple module of a dominant highest weight has finitely many weights. -/
theorem finite_support_finrank_simpleModule (hC : P.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → P.q ^ n ≠ 1) {x : I → ℤ} (hx : (0 ≤ x)) :
    (Function.support fun z : I → ℤ => (Module.finrank k (weightSpace P.rootLattice (SimpleModule P.rootLattice (P.weight x))
      (P.weight z)) : ℤ)).Finite := by
  have hfd := finiteDimensional_simpleModule hC hq hx
  have h1 : {wt : (I →₀ ℤ) →+ ℤ | weightSpace P.rootLattice
      (SimpleModule P.rootLattice (P.weight x)) wt ≠ ⊥}.Finite :=
    WellFoundedGT.finite_ne_bot_of_iSupIndep (iSupIndep_weightSpace hq)
  refine (h1.preimage (P.weight_injective.injOn)).subset fun z hz => ?_
  rw [Function.mem_support] at hz
  rw [Set.mem_preimage, Set.mem_ofPred_eq]
  intro hb
  apply hz
  rw [hb]
  simp

/-- **Weyl's character formula** for the simple modules of the quantum group of a Cartan datum
of finite type at a parameter that is not a root of unity. -/
theorem character_simpleModule (hC : P.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → P.q ^ n ≠ 1)
    {x : I → ℤ} (hx : (0 ≤ x)) :
    character P.rootLattice
        (SimpleModule P.rootLattice (P.weight x)) =
      AddMonoidAlgebra.mapDomain P.weight (P.weylCharacter x) := by
  classical
  have hfd := finiteDimensional_simpleModule hC hq hx
  have hfin := finite_support_finrank_simpleModule hC hq hx
  -- the character in coordinates
  have hχ : ∀ i, AddMonoidAlgebra.mapDomain (P.simpleReflection i)
      (AddMonoidAlgebra.ofCoeff (Finsupp.ofSupportFinite _ hfin)) =
      AddMonoidAlgebra.ofCoeff (Finsupp.ofSupportFinite _ hfin) := by
    intro i
    apply AddMonoidAlgebra.coeff_injective
    ext z
    have hinv := P.simpleReflection_involutive i
    show Finsupp.mapDomain (P.simpleReflection i) (Finsupp.ofSupportFinite _ hfin) z = _
    rw [← hinv z, Finsupp.mapDomain_apply_of_injective hinv.injective, hinv z]
    show ((Module.finrank k (weightSpace P.rootLattice
      (SimpleModule P.rootLattice (P.weight x))
      (P.weight (P.simpleReflection i z))) : ℕ) : ℤ) = (Module.finrank k (weightSpace P.rootLattice (SimpleModule P.rootLattice (P.weight x))
      (P.weight z)) : ℕ)
    rw [finrank_weightSpace_simpleModule_reflect hq hx i z]
  have hW : P.weylCharacter x = AddMonoidAlgebra.ofCoeff (Finsupp.ofSupportFinite _ hfin) := by
    have hL1 : ∀ y : I → ℤ, (Module.finrank k (weightSpace P.rootLattice
        (SimpleModule P.rootLattice (P.weight y)) (P.weight y)) : ℤ) = 1 := by
      intro y
      rw [finrank_weightSpace_simpleModule_self hC hq y]
      rfl
    have hL : ∀ y z : I → ℤ, (Module.finrank k (weightSpace P.rootLattice
        (SimpleModule P.rootLattice (P.weight y)) (P.weight z)) : ℤ) ≠ 0 →
        ∃ ν : I → ℤ, 0 ≤ ν ∧ z = y - P.toWeight ν := by
      intro y z h
      exact exists_of_finrank_weightSpace_simpleModule_ne_zero hq (by exact_mod_cast h)
    obtain ⟨N, hNx, hNsupp, hN⟩ := CartanDatum.exists_conv_eq_of_linked hC
      (fun y z => (Module.finrank k (weightSpace P.rootLattice
        (SimpleModule P.rootLattice (P.weight y)) (P.weight z)) : ℤ))
      (reducedPartition P) (reducedPartition_zero hC hq) hL1 hL
      (exists_reducedPartition_eq_sum hC hq) x
    obtain ⟨N₀, hN₀0, hN₀supp, hN₀⟩ := CartanDatum.exists_conv_eq_of_linked hC
      (fun y z => (Module.finrank k (weightSpace P.rootLattice
        (SimpleModule P.rootLattice (P.weight y)) (P.weight z)) : ℤ))
      (reducedPartition P) (reducedPartition_zero hC hq) hL1 hL
      (exists_reducedPartition_eq_sum hC hq) 0
    refine CartanDatum.weylCharacter_eq_of_conv hC (P.weylLowers hC hq)
      (reducedPartition P) (reducedPartition_zero hC hq)
      (fun z hz => exists_of_reducedPartition_ne_zero hq hz)
      (fun i z => reducedPartition_sub_reflect hC hq i z) hx _ N N₀ hχ ?_ ?_ hNx hN₀0 hNsupp
      hN₀supp
    · rw [hN]
      rfl
    · rw [hN₀]
      funext z
      rw [finrank_weightSpace_simpleModule_zero hq z, AddMonoidAlgebra.one_def,
        AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd h1.symm h2
      · exact absurd h2.symm h1
      · rfl
  rw [hW]
  -- the character of the module
  have hV : ⨆ wt ∈ (hfin.toFinset.image P.weight : Finset ((I →₀ ℤ) →+ ℤ)),
      weightSpace P.rootLattice
        (SimpleModule P.rootLattice (P.weight x)) wt = ⊤ := by
    have hG := LatticeDatum.iSup_weightSpace_of_span (y := x)
      (fun μ => K_smul_simpleVac P.rootLattice (P.weight x) μ)
      (E_smul_simpleVac P.rootLattice (P.weight x))
      (span_simpleVac P.rootLattice (P.weight x))
    rw [eq_top_iff, ← hG]
    refine iSup₂_le fun wt hwt => ?_
    obtain ⟨ν, -, rfl⟩ := hwt
    by_cases h0 : Module.finrank k (weightSpace P.rootLattice
        (SimpleModule P.rootLattice (P.weight x))
        (P.weight (x - P.toWeight ν))) = 0
    · rw [Submodule.finrank_eq_zero.mp h0]
      exact bot_le
    · refine le_iSup₂_of_le (P.weight (x - P.toWeight ν)) ?_ le_rfl
      refine Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (hfin.mem_toFinset.mpr ?_))
      rw [Function.mem_support]
      exact_mod_cast h0
  rw [character_eq_sum hq _ hV, Finset.sum_image fun a _ b _ h => P.weight_injective h]
  apply AddMonoidAlgebra.coeff_injective
  rw [AddMonoidAlgebra.coeff_sum]
  show _ = Finsupp.mapDomain P.weight (Finsupp.ofSupportFinite _ hfin)
  rw [Finsupp.mapDomain, Finsupp.sum]
  rfl

end Character

end QuantumGroup

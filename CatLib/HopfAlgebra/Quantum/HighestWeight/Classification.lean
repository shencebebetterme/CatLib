/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.HopfAlgebra.Quantum.HighestWeight.SemisimpleQuotient
public import CatLib.HopfAlgebra.Quantum.HighestWeight.WeightsSimple
public import CatLib.HopfAlgebra.Quantum.Reducibility.Vanishing
public import CatLib.HopfAlgebra.Quantum.Reducibility.Semisimple
public import CatLib.HopfAlgebra.Quantum.HighestWeight.WeightsBasic

@[expose] public section
namespace CatLib

/-
Classification of the finite-dimensional type 1 modules of a quantum group of finite type.
-/

/-!
# Simple modules of dominant highest weight: classification

Throughout, `P.toCartanDatum` is a Cartan datum of finite type on a finite index set, `P.q` is not a root of
unity, and the quantum group is the one of the root lattice datum.

* `existsUnique_dominant_equiv_simpleModule`: a simple finite-dimensional module of type 1 is
  isomorphic to the simple module of exactly one dominant highest weight.
* `exists_equiv_pi_simpleModule`: a semisimple finite-dimensional module of type 1 is a finite
  direct sum of simple modules of dominant highest weights.
-/

namespace QuantumGroup

open Triangular

variable {I : Type*} [Fintype I] {k : Type*} [Field k] {P : Datum k I}

section MaximalSubmodule

omit [Fintype I] in
/-- For a dominant weight `x`, the vector `F i ^ (x i + 1) • v` of the Verma module lies in the
sum of the proper submodules. -/
theorem F_pow_toNat_smul_vermaVac_mem_sSup {x : I → ℤ} (hx : (0 ≤ x)) (i : I) :
    P.rootLattice.lowering i ^ ((x i).toNat + 1) •
        vermaVac P.rootLattice (P.weight x) ∈
      sSup {N : Submodule P.rootLattice.AlgebraOf
        (VermaModule P.rootLattice (P.weight x)) | N ≠ ⊤} := by
  have hn : P.weight x (P.rootLattice.root i) = (P.d i : ℤ) * ((x i).toNat : ℕ) := by
    rw [LatticeDatum.weight_rootLattice_root, Int.toNat_of_nonneg (hx i)]
  exact F_pow_smul_vermaVac_mem_sSup (P := P) hn

end MaximalSubmodule

section Classification

variable {V : Type*} [AddCommGroup V] [Module k V] [Module P.rootLattice.AlgebraOf V]
  [IsScalarTower k P.rootLattice.AlgebraOf V]

/-- A non-zero finite-dimensional module of type 1 contains a highest weight vector of dominant
weight. -/
theorem exists_isHighestWeightVector_of_isTypeOne [Nontrivial V] [FiniteDimensional k V]
    (hC : P.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → P.q ^ n ≠ 1)
    (hV : IsTypeOne P.rootLattice V) :
    ∃ (x : I → ℤ) (v : V), (0 ≤ x) ∧
      IsHighestWeightVector P.rootLattice V (P.weight x) v := by
  classical
  obtain ⟨v, -, hv0, hEv, c, m, hKv, hsq⟩ := Words.exists_primitive hC hq
    (LatticeDatum.isPreRep_rep P.rootLattice V) (W := ⊤) top_ne_bot
    (fun _ _ _ => Submodule.mem_top) (fun _ _ _ => Submodule.mem_top)
  obtain ⟨f, hf, hfS, hsum⟩ := exists_finsupp_sum_eq
    (S := {wt : (I →₀ ℤ) →+ ℤ | ∀ i, (P.d i : ℤ) ∣ wt (P.rootLattice.root i)})
    ((isTypeOne_iff_iSup P.rootLattice V).1 hV) v
  -- each weight in the support of `v` has the eigenvalues of `v`
  have hc : ∀ wt ∈ f.support, ∀ i,
      c i = ((P.q ^ wt (P.rootLattice.root i) : kˣ) : k) := by
    intro wt hwt i
    have hzero : ∑ wt' ∈ f.support,
        (((P.q ^ wt' (P.rootLattice.root i) : kˣ) : k) - c i) • f wt' = 0 := by
      have h1 : P.rootLattice.toral (P.rootLattice.root i) • v
          = c i • v := hKv i
      rw [← hsum, Finset.smul_sum, Finset.smul_sum] at h1
      rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun wt' _ => ?_
      rw [sub_smul, hf wt' (P.rootLattice.root i)]
    have h2 := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp
      (iSupIndep_weightSpace (P := P) (R := P.rootLattice) (V := V) hq) f.support
      (fun wt' => (((P.q ^ wt' (P.rootLattice.root i) : kˣ) : k) - c i) • f wt')
      (fun wt' _ => Submodule.smul_mem _ _ (hf wt')) hzero wt hwt
    rcases smul_eq_zero.mp h2 with h3 | h3
    · exact (sub_eq_zero.mp h3).symm
    · exact absurd h3 (Finsupp.mem_support_iff.mp hwt)
  have hsupp : f.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    rw [h, Finset.sum_empty] at hsum
    exact hv0 hsum.symm
  obtain ⟨wt₀, hwt₀⟩ := hsupp
  -- the support is the single weight `wt₀`
  have hall : ∀ wt ∈ f.support, wt = wt₀ := by
    intro wt hwt
    refine CartanDatum.weight_ext fun i => ?_
    have h1 : ((P.q ^ wt (P.rootLattice.root i) : kˣ) : k)
        = ((P.q ^ wt₀ (P.rootLattice.root i) : kˣ) : k) := by
      rw [← hc wt hwt i, ← hc wt₀ hwt₀ i]
    have h2 := Words.zpow_injective_of_not_root hq (Units.ext h1)
    rwa [LatticeDatum.rootLattice_root] at h2
  have hv : v = f wt₀ := by
    rw [← hsum]
    exact Finset.sum_eq_single_of_mem wt₀ hwt₀ fun wt hwt hne => absurd (hall wt hwt) hne
  have hmem : v ∈ weightSpace P.rootLattice V wt₀ := by
    rw [hv]
    exact hf wt₀
  -- the weight is integral
  have hint : ∀ i, (P.d i : ℤ) ∣ wt₀ (Finsupp.single i 1) := by
    by_contra hcon
    refine Finsupp.mem_support_iff.mp hwt₀ (hfS wt₀ fun hS => hcon fun i => ?_)
    have := hS i
    rwa [LatticeDatum.rootLattice_root] at this
  obtain ⟨x, rfl⟩ := CartanDatum.exists_weight_eq P.toCartanDatum hint
  -- and dominant
  have hdom : (0 ≤ x) := by
    intro i
    have h1 := hsq i
    rw [hc _ hwt₀ i, LatticeDatum.weight_rootLattice_root, ← Units.val_pow_eq_pow_val,
      ← zpow_natCast, ← zpow_mul] at h1
    have h2 := Words.zpow_injective_of_not_root hq (Units.ext h1)
    have hd : (0 : ℤ) < P.d i := by exact_mod_cast P.pos i
    have h3 : (P.d i : ℤ) * x i = (P.d i : ℤ) * m i := by
      simp only [Nat.cast_ofNat] at h2
      linarith
    have h4 : x i = m i := mul_left_cancel₀ hd.ne' h3
    rw [h4]
    exact Int.natCast_nonneg _
  exact ⟨x, v, hdom, hv0, hmem, hEv⟩

/-- A simple finite-dimensional module of type 1 is isomorphic to the simple module of exactly
one dominant highest weight. -/
theorem existsUnique_dominant_equiv_simpleModule
    [IsSimpleModule P.rootLattice.AlgebraOf V] [FiniteDimensional k V]
    (hC : P.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → P.q ^ n ≠ 1)
    (hV : IsTypeOne P.rootLattice V) :
    ∃! x : I → ℤ, (0 ≤ x) ∧
      Nonempty (V ≃ₗ[P.rootLattice.AlgebraOf]
        SimpleModule P.rootLattice (P.weight x)) := by
  classical
  have hsep := LatticeDatum.serreDatum_wt_ne_one (k := k) hq (LatticeDatum.separates_rootLattice P hC)
  have : Nontrivial V := IsSimpleModule.nontrivial P.rootLattice.AlgebraOf V
  obtain ⟨x, v, hx, hv⟩ := exists_isHighestWeightVector_of_isTypeOne hC hq hV
  refine ⟨x, ⟨hx, nonempty_equiv_simpleModule hsep hv⟩, ?_⟩
  rintro x' ⟨-, ⟨e'⟩⟩
  obtain ⟨e⟩ := nonempty_equiv_simpleModule hsep hv
  -- the highest weight of each of the two simple modules is a weight of the other
  have key : ∀ (y z : I → ℤ),
      Nonempty (SimpleModule P.rootLattice (P.weight y)
        ≃ₗ[P.rootLattice.AlgebraOf]
          SimpleModule P.rootLattice (P.weight z)) →
      ∃ ν : I → ℤ, 0 ≤ ν ∧ y = z - P.toWeight ν := by
    rintro y z ⟨g⟩
    refine exists_of_finrank_weightSpace_simpleModule_ne_zero hq ?_
    rw [← finrank_weightSpace_congr g (P.weight y), finrank_weightSpace_simpleModule_self hC hq y]
    exact one_ne_zero
  obtain ⟨ν, hν, h1⟩ := key x' x ⟨e'.symm.trans e⟩
  obtain ⟨ν', hν', h2⟩ := key x x' ⟨e.symm.trans e'⟩
  have h3 : P.toWeight (ν + ν') = P.toWeight 0 := by
    rw [P.toWeight_add, P.toWeight_zero]
    have : x' = x' - P.toWeight ν' - P.toWeight ν := by rw [← h2, ← h1]
    have h4 : P.toWeight ν' + P.toWeight ν = 0 := by
      have h5 := sub_eq_zero.mpr this
      rw [← h5]
      abel
    rw [add_comm]
    exact h4
  have h4 : ν + ν' = 0 := hC.toWeight_injective h3
  have h5 : ν = 0 := by
    funext i
    have h6 := congrFun h4 i
    have h7 := hν i
    have h8 := hν' i
    simp only [Pi.add_apply, Pi.zero_apply] at h6 h7 h8 ⊢
    omega
  rw [h1, h5, P.toWeight_zero, sub_zero]

/-- A semisimple finite-dimensional module of type 1 is isomorphic to a finite direct sum of
simple modules of dominant highest weights. -/
theorem exists_equiv_pi_simpleModule [FiniteDimensional k V]
    [IsSemisimpleModule P.rootLattice.AlgebraOf V]
    (hC : P.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → P.q ^ n ≠ 1)
    (hV : IsTypeOne P.rootLattice V) :
    ∃ (n : ℕ) (x : Fin n → I → ℤ), (∀ j, 0 ≤ x j) ∧
      Nonempty (V ≃ₗ[P.rootLattice.AlgebraOf]
        ((j : Fin n) → SimpleModule P.rootLattice (P.weight (x j)))) := by
  obtain ⟨n, x, ⟨e⟩⟩ := exists_linearEquiv_pi_simpleModule (P := P)
    (R := P.rootLattice) (V := V) (J := {x : I → ℤ // (0 ≤ x)})
    (fun x => P.weight x.1) (fun N hN => by
      have := hN
      have : FiniteDimensional k N :=
        Module.Finite.of_injective ((N.subtype).restrictScalars k) N.injective_subtype
      obtain ⟨x, ⟨hx, he⟩, -⟩ := existsUnique_dominant_equiv_simpleModule (V := N) hC hq
        (IsTypeOne.submodule hq hV N)
      exact ⟨⟨x, hx⟩, he⟩)
  exact ⟨n, fun j => (x j).1, fun j => (x j).2, ⟨e⟩⟩

end Classification

end QuantumGroup

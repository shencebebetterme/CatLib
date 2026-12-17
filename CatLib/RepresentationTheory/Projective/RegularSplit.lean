/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 22:04:27 +08:00
-/
module

public import CatLib.GroupTheory.CyclicCentralSection
public import CatLib.RepresentationTheory.Projective.FixedOrthogonal
public import CatLib.RepresentationTheory.Projective.KernelAction

/-! # Splitting off a factor where an odd combination is regular

Pass from P/A to its image P/L acting on K/A. For two elements of the
normalizer commuting modulo A, a common nontrivial central section Z/L
is fixed by an odd power of one times a power of the other. Split K/A
orthogonally into the fixed section and its complement. On the complement
the ordered norm makes that combination regular.
-/

public section
namespace CatLib.ProjectiveRep.InvariantWeight
open Subgroup
open scoped commutatorElement

variable {E k : Type*} [Group E] [Field k] [Finite E] {G A K P C L Z : Subgroup E}
    {χ : E → kˣ} {p r : ℕ} [hp : Fact p.Prime] (w : InvariantWeight G A χ)

include w

/-- On a moved section C/A, centralizing Z modulo the kernel L
is sufficient for regularity against C. -/
theorem regular_on_moved (ac : A ≤ C) (ck : C ≤ K) (kg : K ≤ G)
    (ab : ⁅K,K⁆ ≤ A) (az : A ≤ Z) (zg : Z ≤ G) (pz : A.relIndex Z = p ^ r)
    (cop : ¬ p ∣ A.relIndex K) (nz : G ⊓ normalizer (Z : Set E) ≤ normalizer (C : Set E))
    (moved : C ⊓ (G ⊓ normalizer (Z : Set E)) = A)
    (kernel : ∀ l ∈ L, ∀ c ∈ C, ⁅l,c⁆ ∈ A ∧ χ ⁅l,c⁆ = 1)
    {u : E} (hu : u ∈ G ⊓ normalizer (Z : Set E)) (test : ∀ t ∈ Z, ⁅u,t⁆ ∈ L) :
    RegularOver C A χ u := by
  let U := G ⊓ normalizer (C : Set E)
  have cu : C ≤ U := le_inf (ck.trans kg) le_normalizer
  have inc : G ⊓ normalizer (Z : Set E) ≤ U := le_inf inf_le_left nz
  have zu : Z ≤ U := (le_inf zg le_normalizer).trans inc
  have fixed : C ⊓ (U ⊓ normalizer (Z : Set E)) = A := by
    rw [← moved]
    exact le_antisymm (inf_le_inf_left C (inf_le_inf_right _ inf_le_left))
      (inf_le_inf_left C (le_inf inc inf_le_right))
  have prime : ¬ p ∣ A.relIndex C := by
    intro h
    apply cop
    rw [← relIndex_mul_relIndex A C K ac ck]
    exact dvd_mul_of_dvd_left h _
  have s := w.restrict (ac.trans cu) inf_le_left
  intro c hc mem
  have hit : ⁅u,c⁆ ∈ A := commutatorElement_inv c u ▸ A.inv_mem mem
  have cc := (commutator_mono ck ck).trans ab
  rw [← commutatorElement_inv u c, w.inv hit, s.commutator_kernel ac cu az zu
    inf_le_right cc pz prime fixed (inc hu) (fun t ht => kernel _ (test t ht)) hc hit, inv_one]

/-- The two normalizer elements preserve an orthogonal product in which
the first factor is proper and the second admits a regular combination. -/
theorem exists_regular_split (lt : A < K) (kg : K ≤ G) (nk : G ≤ normalizer (K : Set E))
    (ab : ⁅K,K⁆ ≤ A) (full : NoRegularCosets K A χ)
    (ap : A ≤ P) (pg : P ≤ G) (inter : K ⊓ P = A)
    (pp : A.relIndex P = p ^ r) (cop : ¬ p ∣ A.relIndex K)
    (fixed : K ⊓ (G ⊓ normalizer (P : Set E)) = A)
    {x y : E} (hx : x ∈ G ⊓ normalizer (P : Set E)) (hy : y ∈ G ⊓ normalizer (P : Set E))
    (comm : ⁅x,y⁆ ∈ A) :
    ∃ B C : Subgroup E, B < K ∧ C ≤ K ∧ B ⊓ C = A ∧ B ⊔ C = K ∧
      (∀ c ∈ C, ∀ b ∈ B, χ ⁅c,b⁆ = 1) ∧ NoRegularCosets B A χ ∧ NoRegularCosets C A χ ∧
      P ≤ normalizer (B : Set E) ∧ x ∈ normalizer (B : Set E) ∧ y ∈ normalizer (B : Set E) ∧
      x ∈ normalizer (C : Set E) ∧ y ∈ normalizer (C : Set E) ∧
      ∃ m n : ℕ, Odd m ∧ (RegularOver C A χ (x^m * y^n) ∨ RegularOver C A χ (y^m * x^n)) := by
  -- The image P/L is nontrivial because the fixed section of K/A is trivial.
  obtain ⟨L, al, lp, nl, crit, one⟩ := w.exists_action_kernel lt.le kg nk ab ap pg inter pp cop
  have proper : L < P := by
    refine lt_of_le_not_ge lp fun pl => lt.not_ge ?_
    have h : ⁅P,K⁆ ≤ A := commutator_le.mpr fun t ht => (crit _ ht).mp (pl ht)
    rw [commutator_comm] at h
    have eq := (fixed_eq_iff nk pg inter).mpr h
    exact (le_inf le_rfl (le_inf kg (eq.ge.trans inf_le_right))).trans fixed.le
  have div : L.relIndex P ∣ p ^ r := by
    rw [← pp, ← relIndex_mul_relIndex A L P al lp]
    exact dvd_mul_left _ _
  obtain ⟨s, _, ps⟩ := (Nat.dvd_prime_pow hp.out).mp div
  obtain ⟨Z, lz, zp, pz, xz, yz, m, n, odd, test⟩ :=
    exists_cyclic_central_section proper (le_inf pg le_normalizer) nl inf_le_right
      ps hx hy (al comm)
  -- The subgroup Z is normalized by P and has nontrivial image on K/A.
  have az := al.trans lz.le
  have zg := zp.trans pg
  have iz : K ⊓ Z = A :=
    le_antisymm ((inf_le_inf_left K zp).trans inter.le) (le_inf lt.le az)
  have norm := le_normalizer_iff_commutator_le_right.mpr (pz.trans lz.le)
  have dv : A.relIndex Z ∣ p ^ r := by
    rw [← pp, ← relIndex_mul_relIndex A Z P az zp]
    exact dvd_mul_right _ _
  obtain ⟨i, _, pi⟩ := (Nat.dvd_prime_pow hp.out).mp dv
  obtain ⟨B, C, bk, ck, meet, join, ort, fb, fc, eq, moved, nb, nc⟩ :=
    w.exists_fixed_orthogonal lt.le kg nk ab full az zg iz pi cop
  have strict : B < K := by
    refine lt_of_le_of_ne bk fun e => lz.not_ge ?_
    have h := (fixed_eq_iff nk zg iz).mp (eq.symm.trans e)
    rw [commutator_comm] at h
    exact fun z hz => (crit z (zp hz)).mpr (commutator_le.mp h z hz)
  let U := G ⊓ normalizer (Z : Set E)
  have xu : x ∈ U := ⟨hx.1, xz⟩
  have yu : y ∈ U := ⟨hy.1, yz⟩
  refine ⟨B, C, strict, ck, meet, join, ort, fb, fc, (le_inf pg norm).trans nb, nb xu, nb yu,
    nc xu, nc yu, m, n, odd, ?_⟩
  have kernel (l : E) (hl : l ∈ L) (c : E) (hc : c ∈ C) :
      ⁅l,c⁆ ∈ A ∧ χ ⁅l,c⁆ = 1 := ⟨(crit l (lp hl)).mp hl c (ck hc), one l hl c (ck hc)⟩
  have reg {u : E} (hu : u ∈ U) (h : ∀ t ∈ Z, ⁅u,t⁆ ∈ L) : RegularOver C A χ u :=
    w.regular_on_moved (meet.ge.trans inf_le_right) ck kg ab az zg pi cop nc moved kernel hu h
  rcases test with h | h
  · exact Or.inl (reg (U.mul_mem (U.pow_mem xu m) (U.pow_mem yu n)) h)
  · exact Or.inr (reg (U.mul_mem (U.pow_mem yu m) (U.pow_mem xu n)) h)

end CatLib.ProjectiveRep.InvariantWeight

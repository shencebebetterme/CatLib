/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology cc485809, R1537, Lean 4.35.
-/
module

public import CatLib.HopfAlgebra.Quantum.Cartan.RootReflection
public import Mathlib.Data.Fintype.Quotient
public import Mathlib.Logic.Relation
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section
set_option maxHeartbeats 800000
/-! # Connected components of the Cartan diagram

A root can be reflected along a chain of edges until it pairs nontrivially with a
prescribed vertex. Cauchy–Schwarz bounds the ratio of the two symmetrizers.
-/

open CatLib
noncomputable section

open QuantumGroup

namespace CatLib.HopfCohomology.Pointed

variable {ι : Type*}

/-- Connected by edges of the Cartan datum. -/
def componentSetoid (C : CartanDatum ι) : Setoid ι :=
  Relation.EqvGen.setoid fun i j => C.A i j ≠ 0

variable [Finite ι] (C : CartanDatum ι)

/-- The number of the component of an index. -/
def component (i : ι) : ℕ :=
  Finite.equivFin (Quotient (componentSetoid C)) (Quotient.mk _ i)

variable {C}

/-- Two vertices have the same component exactly when a path joins them. -/
theorem component_eq_iff {i j : ι} :
    component C i = component C j ↔ Relation.EqvGen (fun a b => C.A a b ≠ 0) i j := by
  rw [component, component, Fin.val_inj, EmbeddingLike.apply_eq_iff_eq, Quotient.eq]
  rfl

/-- Neighbours have the same component. -/
theorem component_eq_of_cartan_ne_zero {i j : ι} (h : C.A i j ≠ 0) :
    component C i = component C j :=
  component_eq_iff.2 (Relation.EqvGen.rel i j h)

/-- Vertices of different components are not joined. -/
theorem cartan_eq_zero_of_component_ne {i j : ι} (h : component C i ≠ component C j) :
    C.A i j = 0 :=
  of_not_not fun h' => h (component_eq_of_cartan_ne_zero h')

/-- There are no more components than vertices. -/
theorem component_lt (C : CartanDatum ι) (i : ι) : component C i < Nat.card ι :=
  (Finite.equivFin (Quotient (componentSetoid C)) (Quotient.mk _ i)).isLt.trans_le
    (Nat.card_le_card_of_surjective (Quotient.mk _) Quotient.mk_surjective)

/-- What is constant along the edges is constant on a component. -/
theorem eq_of_component_eq {α : Type*} {f : ι → α} (hf : ∀ i j, C.A i j ≠ 0 → f i = f j)
    {i j : ι} (h : component C i = component C j) : f i = f j := by
  rw [component_eq_iff] at h
  induction h with
  | rel a b h => exact hf a b h
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

variable [Fintype ι]

/-- A root of the length at one vertex pairing nontrivially with the other. -/
theorem exists_root_of_component_eq {i j : ι} (h : component C i = component C j) :
    ∃ β ∈ C.roots, C.rootNorm β = 2 * C.d i ∧ C.toWeight β j ≠ 0 := by
  classical
  let reaches (a : ι) := ∃ β ∈ C.roots, C.rootNorm β = 2 * C.d i ∧ C.toWeight β a ≠ 0
  have step {a b : ι} (hab : C.A a b ≠ 0) (ha : reaches a) : reaches b := by
    obtain ⟨β, hβ, hnorm, hne⟩ := ha
    by_cases h0 : C.toWeight β b = 0
    · refine ⟨C.rootReflection a β, C.rootReflection_mem_roots a hβ, ?_, ?_⟩
      · rw [C.rootNorm_rootReflection, hnorm]
      · rw [C.toWeight_rootReflection, CartanDatum.simpleReflection]
        change C.toWeight β b - C.toWeight β a * C.A b a ≠ 0
        rw [h0, zero_sub, neg_ne_zero]
        exact mul_ne_zero hne (fun h => hab ((C.zero_iff a b).mpr h))
    · exact ⟨β,hβ,hnorm,h0⟩
  have hi : reaches i := by
    refine ⟨Pi.single i 1,C.single_mem_roots i,C.rootNorm_single i,?_⟩
    rw [C.toWeight_single]
    change C.A i i ≠ 0
    rw [C.diag]
    norm_num
  have eq : reaches i = reaches j := eq_of_component_eq (f := reaches)
    (fun a b hab => propext ⟨step hab, step (fun h => hab ((C.zero_iff a b).mpr h))⟩) h
  exact Eq.mp eq hi

/-- A bound on the ratio suffices to exclude inverse characters. -/
theorem exists_ratio_of_component_eq (hC : C.IsFiniteType) {i j : ι}
    (h : component C i = component C j) :
    ∃ a b : ℕ, 0 < a + b ∧ a + b ≤ 8 ∧ C.d j * a = C.d i * b := by
  classical
  obtain ⟨β,hβ,hnorm,ht⟩ := exists_root_of_component_eq h
  obtain ⟨i', hnorm', hdvd⟩ := C.exists_rootNorm_eq_and_dvd_form hβ
  have hii' : (C.d i' : ℤ) = C.d i := by linarith
  have hP : C.form β (C.toWeight (Pi.single j 1)) = C.d j * C.toWeight β j := by
    rw [C.form_toWeight_comm, C.form_single_left]
  obtain ⟨q, hq⟩ := hdvd (C.toWeight (Pi.single j 1))
  rw [hP, hii'] at hq
  have hdi : (0 : ℤ) < C.d i := by exact_mod_cast C.pos i
  have hdj : (0 : ℤ) < C.d j := by exact_mod_cast C.pos j
  have hcs := hC.form_toWeight_sq_le β (Pi.single j 1)
  rw [hP, hnorm, C.rootNorm_single] at hcs
  have hdd : (0 : ℤ) < C.d i * C.d j := mul_pos hdi hdj
  generalize C.toWeight β j = t at ht hq hcs
  have h2 : ((C.d j : ℤ) * t) ^ 2 = (C.d i * C.d j : ℤ) * (t * q) := by
    rw [sq]
    nth_rewrite 2 [hq]
    ring
  have hpos : 0 < t * q := by
    have h1 := sq_pos_of_ne_zero (mul_ne_zero hdj.ne' ht)
    rw [h2] at h1
    exact (mul_pos_iff_of_pos_left hdd).mp h1
  have hle : t * q ≤ 4 := by
    rw [h2] at hcs
    apply le_of_mul_le_mul_left _ hdd
    linarith
  have habs : 0 < t.natAbs * q.natAbs ∧ t.natAbs * q.natAbs ≤ 4 := by
    rw [← Int.natAbs_mul]
    omega
  have ht' := Int.natAbs_pos.mpr ht
  have hq' : 0 < q.natAbs := Nat.pos_of_ne_zero (by intro he; simp [he] at habs)
  refine ⟨t.natAbs,q.natAbs,by omega,?_,?_⟩
  · have := Nat.le_mul_of_pos_left q.natAbs ht'
    have := Nat.le_mul_of_pos_right t.natAbs hq'
    omega
  · have h4 := congrArg Int.natAbs hq
    rwa [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at h4

end CatLib.HopfCohomology.Pointed

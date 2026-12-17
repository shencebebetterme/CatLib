/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:59:21 +08:00
-/
module

public import CatLib.GroupTheory.CyclicTwoAction
public import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.Subgroup.Centralizer

/-! # A central subgroup with cyclic 2-part of the action

In a normal p-subgroup choose a nontrivial subgroup of its center
minimal under the two commuting operators. A commuting operator with
nontrivial involutory action on this subgroup can have no nonidentity
fixed point by minimality. It must therefore act by inversion.
-/

public section
namespace CatLib

open Subgroup MulAut

variable {Q : Type*} [Group Q] {M : Subgroup Q} {x y : Q}

private theorem centralizes_iff_conj_eq {a z : Q} :
    a ∈ centralizer {z} ↔ conj a z = z := by
  rw [mem_centralizer_singleton_iff, conj_apply, mul_inv_eq_iff_eq_mul]

/-- A nontrivial involutory action commuting with x and y acts by
inversion on a minimal invariant abelian subgroup. -/
private theorem inverts_minimal_subgroup
    (ab : M ≤ centralizer (M : Set Q))
    (nx : x ∈ normalizer (M : Set Q)) (ny : y ∈ normalizer (M : Set Q))
    (minimal : ∀ N : Subgroup Q, N ≠ ⊥ → N ≤ M →
      x ∈ normalizer (N : Set Q) → y ∈ normalizer (N : Set Q) → M ≤ N)
    {a : Q} (na : a ∈ normalizer (M : Set Q))
    (ax : a ∈ centralizer {x}) (ay : a ∈ centralizer {y})
    (sq : a ^ 2 ∈ centralizer (M : Set Q)) (ne : a ∉ centralizer (M : Set Q))
    {z : Q} (hz : z ∈ M) : conj a z = z⁻¹ := by
  have fix : M ⊓ centralizer {a} = ⊥ := by
    by_contra non
    have xa := mem_centralizer_singleton_iff.mpr (mem_centralizer_singleton_iff.mp ax).symm
    have ya := mem_centralizer_singleton_iff.mpr (mem_centralizer_singleton_iff.mp ay).symm
    have full := minimal _ non inf_le_left
      (inf_normalizer_le_normalizer_inf ⟨nx, le_normalizer xa⟩)
      (inf_normalizer_le_normalizer_inf ⟨ny, le_normalizer ya⟩)
    exact ne (mem_centralizer_iff.mpr fun b hb => mem_centralizer_singleton_iff.mp (full hb).2)
  have az : conj a z ∈ M := (mem_normalizer_iff.mp na _).mp hz
  have zz : conj a (conj a z) = z := by
    rw [← MulAut.mul_apply, ← map_mul, ← pow_two, ← centralizes_iff_conj_eq,
      mem_centralizer_singleton_iff]
    exact (mem_centralizer_iff.mp sq _ hz).symm
  have prod : conj a z * z ∈ M ⊓ centralizer {a} := by
    refine ⟨M.mul_mem az hz, mem_centralizer_singleton_iff.mpr ?_⟩
    symm
    rw [← mem_centralizer_singleton_iff, centralizes_iff_conj_eq, map_mul, zz]
    exact mem_centralizer_iff.mp (ab az) _ hz
  rw [fix, mem_bot] at prod
  exact eq_inv_of_mul_eq_one_left prod

/-- Find a nontrivial central subgroup of R, normalized by x and y,
on which an odd power of one operator is a power of the other. -/
theorem exists_cyclic_central_subgroup [Finite Q] {p : ℕ} [Fact p.Prime]
    (R : Subgroup Q) [R.Normal] [Nontrivial R] (rp : IsPGroup p R)
    (com : Commute x y) :
    ∃ M : Subgroup Q, M ≠ ⊥ ∧ M ≤ R ∧ M ≤ centralizer (R : Set Q) ∧
      x ∈ normalizer (M : Set Q) ∧ y ∈ normalizer (M : Set Q) ∧
      ∃ m n : ℕ, Odd m ∧ (x ^ m * y ^ n ∈ centralizer (M : Set Q) ∨
        y ^ m * x ^ n ∈ centralizer (M : Set Q)) := by
  let V := R ⊓ centralizer (R : Set Q)
  have nv : V ≠ ⊥ := by
    have := rp.center_nontrivial
    obtain ⟨z, nz⟩ := exists_ne (1 : center R)
    have mem : z.val.val ∈ V := by
      refine ⟨z.val.property, mem_centralizer_iff.mpr fun r hr => ?_⟩
      exact congrArg R.subtype (Subgroup.mem_center_iff.mp z.property ⟨r, hr⟩)
    intro eq
    rw [eq, mem_bot] at mem
    exact nz (Subtype.ext (Subtype.ext mem))
  let candidates := {M : Subgroup Q | M ≠ ⊥ ∧ M ≤ V ∧
    x ∈ normalizer (M : Set Q) ∧ y ∈ normalizer (M : Set Q)}
  obtain ⟨M, ⟨ne, mv, nx, ny⟩, least⟩ :=
    (Set.toFinite candidates).exists_minimal
      ⟨V, nv, le_rfl, le_normalizer_of_normal (mem_top x), le_normalizer_of_normal (mem_top y)⟩
  have mr := mv.trans inf_le_left
  have cen := mv.trans inf_le_right
  have ab : M ≤ centralizer (M : Set Q) := cen.trans (centralizer_le mr)
  let D := normalizer (M : Set Q) ⊓ (centralizer {x} ⊓ centralizer {y})
  have invert {a : Q} (ha : a ∈ D) (sq : a ^ 2 ∈ centralizer (M : Set Q))
      (na : a ∉ centralizer (M : Set Q)) {z : Q} (hz : z ∈ M) : conj a z = z⁻¹ :=
    inverts_minimal_subgroup ab nx ny
      (fun N n h u v => least ⟨n, h.trans mv, u, v⟩ h) ha.1 ha.2.1 ha.2.2 sq na hz
  refine ⟨M, ne, mr, cen, nx, ny, exists_odd_power_product_mem (D := D) ?_
    ⟨nx, mem_centralizer_singleton_iff.mpr rfl, mem_centralizer_singleton_iff.mpr com.eq⟩
    ⟨ny, mem_centralizer_singleton_iff.mpr com.eq.symm, mem_centralizer_singleton_iff.mpr rfl⟩ com⟩
  intro a ha b hb sa sb na nb
  refine mem_centralizer_iff.mpr fun z hz => ?_
  symm
  rw [← mem_centralizer_singleton_iff, centralizes_iff_conj_eq, map_mul, MulAut.mul_apply,
    invert hb sb nb hz, map_inv, invert ha sa na hz, inv_inv]

end CatLib

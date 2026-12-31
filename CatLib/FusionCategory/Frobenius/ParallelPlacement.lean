/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 23:23:05 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ParallelDescent
public import CatLib.FusionCategory.Frobenius.TripleBoundary

/-! # Removing a gap in a system of marked cuts -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open ArtinBraid BraidPadding Sphere Disk Disk.Intervals Disk.Cuts Function
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


namespace Double
variable {n m r i j k : ℕ}

open External External.Chord
variable {S T : Finset ℕ} {z : Fin n}
    {G : Type} [Group G]

theorem rotate_twist (i m k n : ℕ) (e : i+k+m ≤ n) :
    MulAut.conj (rotation n ^ k) (twist (strand n) i m) = twist (strand n) (i+k) m := by
  let q := place (strand_artin n) i m (by omega)
  have p : Places (strand n) (i+k) ((MulAut.conj (rotation n ^ k)).toMonoidHom.comp q) := by
    intro t
    change rotation n ^ k * q (generator m t) * (rotation n ^ k)⁻¹ = _
    rw [show q (generator m t) = _ from placed (strand_artin n) i m (by omega) t,
      strand,strand,dite_eq_left (by omega),dite_eq_left (by omega),
      rotation_power _ k (by simp only; omega),mul_inv_cancel_right]
    congr 1
    exact Fin.ext (by simp only; omega)
  rw [← (placed (strand_artin n) i m (by omega)).twist_map]
  exact p.twist_map

/-- When the last cut is missing we first rotate by one. This keeps
the distinguished outside mark in the first packet. -/
structure Placement (n : ℕ) (T S : Finset ℕ) where
  z : Fin n
  k : ℕ
  e : T ≃o S
  atCut : ∀ i : T, (e i).val + k = gap z i.val
  ok : T ⊆ Finset.Icc 1 n

namespace Placement
variable (d : Placement n T S)

def incl (r : ℕ) : orderedMoving (n := n+1) r 1 S →* Full r (n+1) :=
  (MulAut.conj (project r _ (rotation _ ^ d.k))).toMonoidHom.comp
    ((includeOrdered r _).comp (orderedMoving r 1 S).subtype)

theorem inj (r : ℕ) : Injective (d.incl r) :=
  (MulAut.conj _).injective.comp ((include_injective _ _).comp Subtype.val_injective)

theorem on_edge (r : ℕ) {a b : T} (ab : a < b) :
    d.incl r (edge (n+1) r (d.e a) (d.e b)) = expanded r d.z a b := by
  have t := d.atCut b
  have u := d.atCut a
  have bn : (d.e b).val + d.k ≤ n+1 := by
    rw [t,gap]; have := (Finset.mem_Icc.mp (d.ok b.property)).2; split <;> omega
  have l : (d.e a).val < (d.e b).val := d.e.strictMono ab
  rw [incl,MonoidHom.comp_apply,MonoidHom.comp_apply,Subgroup.subtype_apply,
    edge_val _ _ (d.e.strictMono ab),reorder_one]
  change project r _ (rotation _ ^ d.k) * project r _ (between _ _ _).val *
    (project r _ (rotation _ ^ d.k))⁻¹ = _
  rw [← map_inv,← map_mul,← map_mul,between_val l (by omega)]
  change project r _ (MulAut.conj _ _) = _
  rw [rotate_twist _ _ _ _ (by omega),expanded,arc,← t,← u]
  simp only [Nat.add_sub_add_right]

theorem central (r : ℕ) (p : orderedMoving (n := n+1) r 1 S) :
    Commute (line r (n+1) d.z) (d.incl r p) := by
  let K := (Subgroup.centralizer {line r (n+1) d.z}).comap (d.incl r)
  have c : ⊤ ≤ K := by
    apply generated
    intro a b ab
    obtain ⟨a,rfl⟩ := d.e.surjective a
    obtain ⟨b,rfl⟩ := d.e.surjective b
    have lt := d.e.lt_iff_lt.mp ab
    unfold K
    rw [Subgroup.mem_comap,Subgroup.mem_centralizer_singleton_iff,
      d.on_edge _ lt]
    exact (read_expanded r d.z (show a.val < b.val from lt)
      (Finset.mem_Icc.mp (d.ok b.property)).2).1.symm.eq
  exact (Subgroup.mem_centralizer_singleton_iff.mp (c (Subgroup.mem_top p))).symm

theorem match_edge (f : orderedMoving (n := n+1) r 1 S →* G)
    {a b : T} (ab : a < b) :
    Matches d.z (d.incl r) f (edge n r a b).val (f (edge (n+1) r (d.e a) (d.e b))) := by
  have bn := (Finset.mem_Icc.mp (d.ok b.property)).2
  obtain ⟨_,l,h⟩ := read_expanded r d.z (show a.val < b.val from ab) bn
  rw [edge_val n r ab,reorder_one]
  refine ⟨between n a b,_,l,rfl,rfl,?_⟩
  rw [d.on_edge _ ab,between_val ab bn]
  exact h

theorem remove (f : orderedMoving (n := n+1) r 1 S →* G)
    (onto : Surjective f) (center : ∀ u : G, (∀ v, Commute v u) → u = 1) :
    ∃ q : orderedMoving (n := n) r 1 T →* G, Surjective q ∧
      ∀ a b : T, a < b → q (edge n r a b) = f (edge (n+1) r (d.e a) (d.e b)) := by
  have kill (p) (h : ∀ w, Commute w p) : f p = 1 := by
    apply center
    intro x
    obtain ⟨w,rfl⟩ := onto x
    exact (h _).map f
  obtain ⟨q,t⟩ := Matches.descend (d.central r) (d.inj r) kill
    (orderedMoving (n := n) r 1 T) fun L h =>
      generated L (fun a b ab => h _ ⟨_,d.match_edge f ab⟩)
  have l : ⊤ ≤ q.range.comap f := by
    apply generated
    intro a b ab
    obtain ⟨a,rfl⟩ := d.e.surjective a
    obtain ⟨b,rfl⟩ := d.e.surjective b
    exact ⟨_,t _ _ (d.match_edge f (d.e.lt_iff_lt.mp ab))⟩
  refine ⟨q,?_,fun a b ab => t _ _ (d.match_edge f ab)⟩
  intro x
  obtain ⟨p,rfl⟩ := onto x
  exact l (Subgroup.mem_top p)

end Placement

end Double

end CatLib.Frobenius.Growth

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 14:13:45 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LocalMonodromy
public import CatLib.FusionCategory.Frobenius.IntervalInfinity

/-! # Local braid groups of nested collisions

After ordering the leaves of a collision tree, every cluster is a block
of consecutive strands. Its coordinates are the starting position and
the number of strands. No braid commutation relations are assumed.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External
open ArtinBraid BraidPadding Disk Disk.Intervals
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

structure CollisionTree (n : ℕ) where
  blocks : Set (ℕ × ℕ)
  bound : ∀ p ∈ blocks, p.1 + p.2 ≤ n
  compatible : ∀ p ∈ blocks, ∀ q ∈ blocks,
    p.1 + p.2 ≤ q.1 ∨ q.1 + q.2 ≤ p.1 ∨
    (p.1 ≤ q.1 ∧ q.1 + q.2 ≤ p.1 + p.2) ∨ (q.1 ≤ p.1 ∧ p.1 + p.2 ≤ q.1 + q.2)

variable {n : ℕ}

namespace CollisionTree
variable (t : CollisionTree n)

def generators : Set (GroupOn n) :=
  (fun p : ℕ × ℕ => twist (strand n) p.1 p.2) '' t.blocks

theorem commute {g h : GroupOn n} (hg : g ∈ t.generators) (hh : h ∈ t.generators) :
    Commute g h := by
  obtain ⟨p,hp,rfl⟩ := hg
  obtain ⟨q,hq,rfl⟩ := hh
  rcases t.compatible p hp q hq with a|a|⟨a,b⟩|⟨a,b⟩
  · exact disjoint (strand_artin _) _ _ _ _ (t.bound q hq) a
  · exact (disjoint (strand_artin _) _ _ _ _ (t.bound p hp) a).symm
  · exact nested (strand_artin _) _ _ _ _ (t.bound p hp) a b
  · exact (nested (strand_artin _) _ _ _ _ (t.bound q hq) a b).symm

def inertia : Subgroup (GroupOn n) := Subgroup.closure t.generators

theorem central : t.inertia ≤ Subgroup.centralizer (t.inertia : Set _) := by
  rw [inertia,Subgroup.centralizer_closure,Subgroup.closure_le]
  intro x hx
  exact Subgroup.mem_centralizer_iff.mpr fun _ hy => (t.commute hy hx).eq

theorem product {g : GroupOn n} (h : g ∈ t.inertia) : TwistProduct g := by
  unfold inertia at h
  induction h using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨p,hp,rfl⟩ := hx
    exact .disk (interval_twist n _ _ (t.bound p hp))
  | one => exact .disk (interval_twist n 0 0 (by omega))
  | mul x y hx hy ih jh =>
    exact .mul ih jh (Subgroup.mem_centralizer_iff.mp (t.central hy) x hx)
  | inv _ _ ih => exact .inv ih

end CollisionTree

theorem addStrand_interval (i m : ℕ) (hm : i+m ≤ n) :
    addStrand n (twist (strand n) i m) = twist (strand (n+1)) (i+1) m := by
  let f := place (strand_artin n) i m hm
  rw [← (placed (strand_artin n) i m hm).twist_map]
  suffices Places (strand (n+1)) (i+1) ((addStrand n).comp f) from this.twist_map
  intro k
  rw [MonoidHom.comp_apply,show f (generator m k) = _ from placed (strand_artin n) i m hm k,
    strand,strand,dite_eq_left (by omega),dite_eq_left (by omega),addStrand_generator]
  congr 1
  apply Fin.ext
  simp only [shift]
  omega

/-- One standard collision per size and arbitrary choices of base path
exhaust the disk twists, including those obtained by adding strands. -/
theorem disk_collision {g : GroupOn n} (h : DiskTwist g) :
    ∃ (m : ℕ) (a : GroupOn n), m ≤ n ∧ g = a * twist (strand n) (n-m) m * a⁻¹ := by
  induction h with
  | full n => exact ⟨n,1,le_rfl,by rw [Nat.sub_self,full_interval,one_mul,inv_one,mul_one]⟩
  | @add n g _ ih =>
    obtain ⟨m,a,hm,rfl⟩ := ih
    refine ⟨m,addStrand n a,by omega,?_⟩
    rw [map_mul,map_mul,map_inv,addStrand_interval _ _ (by omega),
      show n+1-m = n-m+1 by omega]
  | conjugate _ b ih =>
    obtain ⟨m,a,hm,rfl⟩ := ih
    exact ⟨m,b*a,hm,by group⟩

end CatLib.Frobenius.External

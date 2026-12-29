/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:50:53 +08:00
-/
module

public import CatLib.Classification.RankFive.Modular.AdjointSpectrum
public import CatLib.FusionCategory.Braid.Tower.Occurrence
public import CatLib.FusionCategory.Braid.Tower.Fullness
public import CatLib.FusionCategory.FusionChannels.GeneratorExtension

/-! # The directed fusion graph of the adjoint A₂ generator

At depth six all vertices occur. Even after saturation, every pair of
distinct predecessors can be mixed. This replaces the cup-cap argument
for old blocks, which would require a self-dual generator.
-/

@[expose] public section
noncomputable section
namespace CatLib.AdjointThreeFour
open CategoryTheory MonoidalCategory FusionCenter BraidTower TensorLink
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

def reach : Fin 7 → Finset (Fin 5) :=
  ![{0}, {3}, {2,4}, {0,1,4}, {0,1,2,3}, {1,2,3,4}, Finset.univ]

def stage (n : ℕ) : Fin 7 := ⟨min n 6, by omega⟩
private def bump (n : Fin 7) : Fin 7 := stage (n.val+1)

private theorem stage_succ (n : ℕ) : stage (n+1) = bump (stage n) := by
  apply Fin.ext
  simp only [bump,stage]
  omega

private theorem reach_next (n : Fin 7) (i : Fin 5) :
    i ∈ reach (bump n) ↔ ∃ j ∈ reach n, 0 < rule j 3 i :=
  (by decide : ∀ n i, i ∈ reach (bump n) ↔ ∃ j ∈ reach n, 0 < rule j 3 i) n i

private abbrev gap (z i j : Fin 5) : Prop :=
  ∀ l, 0 < rule 3 3 l → 0 < rule z l i →
    (degree z + degree i + 2) % 7 ≠ (degree j * 2 + degree l) % 7

private theorem mix : ∀ (n : Fin 7) (i j k : Fin 5), j ∈ reach (bump n) →
    k ∈ reach (bump n) → 0 < rule j 3 i → 0 < rule k 3 i → j ≠ k →
    ∃ z ∈ reach n, 0 < rule z 3 j ∧ 0 < rule z 3 k ∧
      (∀ l, 0 < rule z 3 l → 0 < rule l 3 i → l = j ∨ l = k) ∧
      (gap z i j ∨ gap z i k) := by
  decide +kernel

open scoped Classical
section
variable {C : Type*} [Category.{0} C] [FusionCategory ℂ C]
    {e : Fin 5 ≃ SimpleClass C} (h : categoryTable ℂ e = rule)
local notation "X" => SimpleClass.rep (e 3)
include h

theorem edge (i j : Fin 5) : Edge X (e i) (e j) ↔ 0 < rule i 3 j := by
  rw [← multiplicity h]
  exact occurs_iff

theorem occurs (n : ℕ) (i : Fin 5) :
    Occurs (tower X n) (e i) ↔ i ∈ reach (stage n) := by
  induction n generalizing i with
  | zero =>
    rw [Occurs.zero,← unit h,e.injective.eq_iff]
    exact Finset.mem_singleton.symm
  | succ n ih =>
    rw [Occurs.step,e.surjective.exists,stage_succ,reach_next]
    simp only [ih,edge h]

theorem covers : Covers (tower X 6) := by
  intro j
  obtain ⟨i,rfl⟩ := e.surjective j
  exact (occurs h _ _).mpr (Finset.mem_univ _)

end

variable {C : Type*} [Category.{0} C] [BraidedFusionCategory ℂ C]
    {e : Fin 5 ≃ SimpleClass C} (h : categoryTable ℂ e = rule) (r : RibbonStructure C)
local notation "X" => SimpleClass.rep (e 3)
local notation "q" => twistScalar ℂ r (e 3)
include h

private theorem excluded {z i j : Fin 5} (g : gap z i j) :
    Excluded r (e 3) (e z) (e i) (e j) := by
  intro l a b
  obtain ⟨l,rfl⟩ := e.surjective l
  have m : 0 < rule z l i := by
    rw [← (congrFun (congrFun (congrFun h z) l) i)]
    exact occurs_iff.mp b
  have nz := g l ((edge h 3 l).mp a) m
  have p := primitive h r
  rw [(phases h r).2 z,(phases h r).2 i,(phases h r).2 j,(phases h r).2 l,
    ← pow_add,← pow_add,← pow_mul,← pow_add]
  intro w
  apply nz
  apply p.pow_inj (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
  rw [p.eq_orderOf,pow_mod_orderOf,pow_mod_orderOf]
  exact w

theorem paths (n : ℕ) (i j k : SimpleClass C) :
    Occurs (tower X (n+1)) j → Occurs (tower X (n+1)) k →
    Edge X j i → Edge X k i → j ≠ k →
      ∃ z, Occurs (tower X n) z ∧ TwoPaths r (e 3) z i j k := by
  obtain ⟨i,rfl⟩ := e.surjective i
  obtain ⟨j,rfl⟩ := e.surjective j
  obtain ⟨k,rfl⟩ := e.surjective k
  rw [edge h,edge h,occurs h,occurs h,stage_succ,Ne,e.injective.eq_iff]
  intro a b u v ne
  obtain ⟨z,hz,l,r',all,p⟩ := mix _ _ _ _ a b u v ne
  refine ⟨e z,(occurs h _ _).mpr hz,(edge h _ _).mpr l,(edge h _ _).mpr r',?_,
    p.imp (excluded h r) (excluded h r)⟩
  intro j'
  obtain ⟨t,rfl⟩ := e.surjective j'
  rw [edge h,edge h,e.injective.eq_iff,e.injective.eq_iff]
  exact all t

end CatLib.AdjointThreeFour

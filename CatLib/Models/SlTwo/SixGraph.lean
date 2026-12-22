/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 00:32:01 +08:00
-/
module

public import CatLib.Models.SlTwo.SixPhase
public import CatLib.Modular.WZW.OddOrthogonal.Skein

/-! # The adjoint tensor graph at level six -/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo.SU2.Six
open CategoryTheory MonoidalCategory FusionCenter Transitive Fermionic Complex
open scoped Classical ComplexConjugate
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open WZW.OrthogonalDiagram BraidTower TensorLink
variable {C : Type*} [Category.{0} C] [BraidedFusionCategory ℂ C]
local notation "L" => SimpleClass C
local notation "o" => fusionUnitClass (C:=C) ℂ
local notation "T" => twistScalar ℂ

abbrev N (a b c : Fin 4) : ℕ := evenTable 6 a b c

def phase : Fin 4 → ℂ := ![1,I,-I,-1]

structure Sector (C : Type*) [Category.{0} C] [BraidedFusionCategory ℂ C] where
  label : Fin 4 ≃ SimpleClass C
  ribbon : RibbonStructure C
  unit : label 0 = fusionUnitClass ℂ
  rule : ∀ a b c, fusionMultiplicity ℂ (label a).rep (label b).rep (label c).rep = N a b c
  twist : ∀ a, twistScalar ℂ ribbon (label a) = phase a
  dim : ribbonSimpleDimension ribbon (label 1) = (qdim 6 2 : ℂ)

namespace Sector
variable (G : Sector C)
local notation "X" => SimpleClass.rep (G.label 1)

theorem edge (a b c : Fin 4) : Edge (G.label b).rep (G.label a) (G.label c) ↔ 0 < N a b c := by
  rw [← G.rule]
  exact occurs_iff

theorem one (i : Fin 4) : Occurs (tower X 1) (G.label i) ↔ i = 1 := by
  rw [Graph.step]
  simp only [Graph.zero,← G.unit,exists_eq_left,G.edge]
  exact (by decide : ∀ i : Fin 4, 0 < N 0 1 i ↔ i = 1) i

theorem two (i : Fin 4) : Occurs (tower X 2) (G.label i) ↔ i ≠ 3 := by
  rw [Graph.step,G.label.surjective.exists]
  simp only [G.one,exists_eq_left,G.edge]
  exact (by decide : ∀ i : Fin 4, 0 < N 1 1 i ↔ i ≠ 3) i

theorem all (n : ℕ) (h : 3 ≤ n) : Covers (tower X n) := by
  induction n, h using Nat.le_induction with
  | base =>
    intro j
    obtain ⟨i,rfl⟩ := G.label.surjective j
    change Occurs (tower X 3) (G.label i)
    rw [Graph.step,G.label.surjective.exists]
    simp only [G.two,G.edge]
    exact (by decide : ∀ i : Fin 4, ∃ j, j ≠ 3 ∧ 0 < N j 1 i) i
  | succ n _ ih =>
    intro j
    obtain ⟨i,rfl⟩ := G.label.surjective j
    obtain ⟨k,e⟩ := (by decide : ∀ i : Fin 4, ∃ k, 0 < N k 1 i) i
    exact Graph.step.mpr ⟨_,ih (G.label k),(G.edge _ _ _).mpr e⟩

theorem excluded : Excluded G.ribbon (G.label 1) (G.label 1) (G.label 2) (G.label 1) := by
  intro l
  obtain ⟨a,rfl⟩ := G.label.surjective l
  change Edge X (G.label 1) (G.label a) → _
  rw [G.edge,G.edge,G.twist,G.twist,G.twist]
  intro u v
  rcases (by decide : ∀ a : Fin 4, 0 < N 1 1 a → 0 < N 1 a 2 → a = 1 ∨ a = 2) a u v with rfl|rfl <;>
    norm_num [phase,I_sq] <;> intro h <;> have e := congrArg Complex.re h <;> norm_num at e

theorem connected : Connected G.ribbon (G.label 1) := by
  intro n i j k h a b p q ne
  obtain ⟨i,rfl⟩ := G.label.surjective i
  obtain ⟨j,rfl⟩ := G.label.surjective j
  obtain ⟨k,rfl⟩ := G.label.surjective k
  rw [G.edge] at p q
  have d : j ≠ k := fun e => ne (congrArg G.label e)
  match n with
  | 0 => exact (d (((G.one _).mp a).trans ((G.one _).mp b).symm)).elim
  | 1 =>
    have f := (by decide : ∀ i j k : Fin 4, i ≠ 1 → j ≠ 3 → k ≠ 3 →
      0 < N j 1 i → 0 < N k 1 i → j ≠ k → i = 2 ∧
        ((j = 1 ∧ k = 2) ∨ (j = 2 ∧ k = 1))) i j k (mt (G.one _).mpr h)
          ((G.two _).mp a) ((G.two _).mp b) p q d
    obtain ⟨rfl,f⟩ := f
    refine ⟨G.label 1,(G.one 1).mpr rfl,(G.edge _ _ _).mpr ?_,(G.edge _ _ _).mpr ?_,?_,?_⟩
    · rcases f with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
    · rcases f with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
    · intro l
      obtain ⟨l,rfl⟩ := G.label.surjective l
      rw [G.edge,G.edge,G.label.injective.eq_iff,G.label.injective.eq_iff]
      rcases f with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases l <;> decide
    rcases f with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact .inl G.excluded
    exact .inr G.excluded
  | 2 =>
    have e : i = 3 := by by_contra z; exact h ((G.two _).mpr z)
    subst i
    exact (d ((by decide : ∀ j k : Fin 4, 0 < N j 1 3 → 0 < N k 1 3 → j = k) j k p q)).elim
  | n+3 => exact (h (G.all _ (by omega) _)).elim

end Sector
end CatLib.SlTwo.SU2.Six

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:08:40 +08:00
-/
module

public import CatLib.Modular.WZW.TypeFLetter
public import CatLib.Modular.WZW.F4Short
public import CatLib.HopfAlgebra.Quantum.GradedSimple

/-! # Propagation in the F₄ short-root graph

At every WZW level, the quantum integers of orders two and three are
nonzero. The former makes the bidirectional edges invertible on the
vertex lines, and the latter separates the two zero-weight vertices.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeF
open DynkinType QuantumGroup QuantumGroup.Lusztig QuantumGroup.F4Vector WeightModule
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable (k : ℕ)
local notation "D" => DynkinType.quantumDatum F₄ k
local notation "X" => F4Short.module26 k
local notation "B" => graph.basis (D) valid
local notation "δ" => graph.two (D)

private theorem small_ne (i : Fin 4) (r : ℕ) (hr : 0 < r) (hl : r ≤ 3) :
    quantumInteger ℂ ((D).param i) r ≠ 0 := by
  intro h
  have he := Nat.le_of_dvd hr ((F₄.quantumInteger_eq_zero_iff k i r).mp h)
  have hp := F₄.corootScale_pos i
  unfold corootScale at hp
  rw [dualCoxeter_F₄] at he
  have := Nat.le_mul_of_pos_left (k+9) hp
  omega

theorem two_ne : (δ) ≠ 0 := small_ne k graph.short 2 (by decide) (by decide)

theorem determinant_ne : (δ) * (δ) - 1 ≠ 0 := by
  let q := (D).param graph.short
  have h₁ : quantumInteger ℂ q 1 = 1 := quantumInteger_one (D) _
  have h₂ : quantumInteger ℂ q 2 = weight q (-1) + weight q 1 := by
    rw [show (2 : ℤ) = 1+1 by decide,quantumInteger_add,h₁,mul_one,mul_one]
  suffices quantumInteger ℂ q 3 = (δ) * (δ) - 1 by
    rw [← this]
    exact small_ne k graph.short 3 (by decide) (by decide)
  change _ = quantumInteger ℂ q 2 * quantumInteger ℂ q 2 - 1
  rw [show (3 : ℤ) = 2+1 by decide,quantumInteger_add,h₁,h₂,mul_one,
    add_mul,mul_add (weight q 1), ← weight_add, ← weight_add,add_neg_cancel,weight_zero,
    show (1 : ℤ)+1 = 2 by decide]
  ring

private theorem links : ∀ a : Fin 26, a ≠ 0 → ∃ b : Fin 26, b < a ∧ ∃ i : Fin 4,
    (arrow .pos i a = some (b,0) ∨ arrow .pos i a = some (b,1)) ∧
    (arrow .neg i b = some (a,0) ∨ arrow .neg i b = some (a,1)) := by
  decide +kernel

theorem graph_action {s : Half} {i : Fin 4} {a b : Fin 26} {m : ℕ}
    (h : arrow s i a = some (b,m)) :
    (X).obj.ρ (dp (D) s i 1) ((B) a) = (δ) ^ m • (B) b := by
  change (graph.representation (D) valid).ρ _ _ = _
  rw [graph.dp_basis]
  have e : graph.column s i a 1 = some (b,m) := h
  rw [e]
  rfl

variable (S : GradedSubmodule (F4Short.module26 k))

private theorem follow {s : Half} {i : Fin 4} {a b : Fin 26}
    (h : arrow s i a = some (b,0) ∨ arrow s i a = some (b,1))
    (ha : (B) a ∈ S.space) : (B) b ∈ S.space := by
  obtain ⟨m,hm⟩ : ∃ m, arrow s i a = some (b,m) :=
    h.elim (fun e => ⟨0,e⟩) (fun e => ⟨1,e⟩)
  apply (S.space.smul_mem_iff (pow_ne_zero m (two_ne k))).mp
  rw [← graph_action k hm]
  exact S.action (dp (D) s i 1) ((B) a) ha

theorem graph_connected (a : Fin 26) : (B) a ∈ S.space ↔ (B) 0 ∈ S.space := by
  by_cases h : a = 0
  · rw [h]
  obtain ⟨b,hb,i,u,v⟩ := links a h
  exact Iff.trans ⟨follow k S u,follow k S v⟩ (graph_connected b)
termination_by a.val
decreasing_by exact hb

theorem graph_top {a : Fin 26} (ha : (B) a ∈ S.space) : S.space = ⊤ := by
  have h := (graph_connected k S a).mp ha
  apply top_unique
  intro x _
  rw [← (B).sum_repr x]
  exact S.space.sum_mem fun i _ => S.space.smul_mem _ ((graph_connected k S i).mpr h)

end CatLib.WZW.TypeF

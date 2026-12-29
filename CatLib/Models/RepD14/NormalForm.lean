/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:13:09 +08:00
-/
module

public import CatLib.Models.RepD14.Plan
import Mathlib.Tactic.LinearCombination

/-! # Normal form for the associator of the order-fourteen dihedral rule

Two initial entries are equal and add up to one. Once these are fixed,
the marked phase determines all the other entries by triangular
reconstruction. Only then do we impose the remaining pentagon giving
the seventh power of the phase.
-/

@[expose] public section
namespace CatLib.RepD14.Symbols
open FSymbol FusionMat

set_option maxHeartbeats 1500000
set_option maxRecDepth 32768

private theorem initial {F G : Table} (h : Coherent N F G 0) (v : Fixed F) :
    F 2 2 2 2 0 0 = 1 / 2 ∧ F 2 2 2 2 0 1 = 1 / 2 := by
  have l : ∀ {t u y}, N t u y → F 0 t u y t y = 1 :=
    h.2.2.2.1.left_unit h.2.1 h.1 h.2.2.1 unit_left
  have r : ∀ {s t x}, N s t x → F s t 0 x x t = 1 :=
    h.2.2.2.1.right_unit h.2.1 h.1 h.2.2.1 unit_right
  have m : ∀ a b c, N a b c → F a 0 b c a b = 1 := h.2.2.2.1
  have p₁ := h.2.1 2 2 3 3 4 0 3 4 4
  have p₂ := h.2.1 2 2 3 4 3 0 3 3 4
  have p₃ := h.2.1 1 2 2 3 3 2 1 4 3
  have p₄ := h.2.1 2 2 2 3 4 0 2 4 4
  have p₅ := h.2.1 2 2 2 4 4 0 2 4 3
  have p₆ := h.2.1 2 1 2 4 4 2 0 3 3
  have same := h.2.1 2 1 2 2 2 2 0 0 1
  have add := h.2.1 2 2 2 3 4 0 2 4 3
  simp (disch := decide +kernel) only [Fin.sum_univ_five,h.1.eq_zero,l,m,r,
    v.f122120,v.f124323,v.f212022,v.f223302,v.f223434,v.f224334,v.f233424,v.f234423,
    mul_zero,zero_mul,zero_add,add_zero,mul_one,one_mul] at p₁ p₂ p₃ p₄ p₅ p₆ same add
  have a : F 2 2 2 2 0 3 = 1 := p₄.symm.trans p₁
  have b : F 2 2 4 4 0 3 = 1 := p₅.trans a
  rw [b,one_mul] at p₆
  simp only [p₆,b,p₂,p₃,mul_one] at add
  constructor
  · linear_combination (same - add) / 2
  · linear_combination -(same + add) / 2

private theorem root {z : ℂ} (h : Pentagon (symbol z)) : z ^ 7 = 1 := by
  have p := h 2 2 2 4 2 3 4 4 3
  have a : symbol z 3 2 4 2 4 4 = z ^ 3 := by
    change RootTerm.eval z (⟨2,3⟩ : Term) / 2 = _
    norm_num
  have b : symbol z 2 2 4 2 3 3 = z ^ 4 := by
    change RootTerm.eval z (⟨2,4⟩ : Term) / 2 = _
    norm_num
  have c (i j k d x y) (e : numerator i j k d x y = ⟨2,0⟩) :
      symbol z i j k d x y = 1 := by norm_num [symbol,e]
  simp (disch := decide +kernel) only [Fin.sum_univ_five,(supported z).eq_zero,
    a,b,c,mul_zero,zero_add,add_zero,mul_one] at p
  exact (pow_add z 3 4).trans p

theorem determined {F G : Table} (h : Coherent N F G 0) (v : Fixed F) :
    phase F ^ 7 = 1 ∧ F = symbol (phase F) := by
  obtain ⟨a,b⟩ := initial h v
  have q : F 2 3 2 4 4 4 = phase F := by simp [phase,v.f222433,v.f424044]
  have nz : phase F ≠ 0 := by
    rw [← q]
    exact h.2.2.1.ne_zero h.1 (by decide) (by decide) (by decide)
  have eqn : F = symbol (phase F) := by
    apply Dihedral.Symbols.reconstruct h nz (supported _) starts solves
    simp only [seed,List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true]
    exact ⟨v.f122120,v.f124323,v.f143242,v.f211220,v.f212022,a,b,v.f222433,v.f223032,
      v.f223132,v.f223302,v.f223434,v.f224334,v.f232022,q,v.f233424,v.f234243,v.f234423,
      v.f243243,v.f244042,v.f244142,v.f312232,v.f343033,v.f412442,v.f424044,
      v.f434233,v.f444322⟩
  exact ⟨root (eqn ▸ h.2.1),eqn⟩

/-- Complete unital gauge classification of the numerical pentagon. -/
theorem normalForm {F G : Table} (h : Coherent N F G 0) :
    phase F ^ 7 = 1 ∧ ∃ g : Gauge, UnitalGauge 0 g ∧ gauge g F = symbol (phase F) := by
  obtain ⟨g,u,v⟩ := fix h
  obtain ⟨root,e⟩ := determined (h.rescale u) v
  rw [phase_gauge] at root e
  exact ⟨root,g,u,e⟩

theorem gauge_iff {z w : ℂ} :
    (∃ g : Gauge, gauge g (symbol z) = symbol w) ↔ z = w := by
  constructor
  · rintro ⟨g,e⟩
    have h := phase_gauge (symbol z) g
    rwa [e, phase_symbol, phase_symbol, eq_comm] at h
  · rintro rfl
    exact ⟨1,by funext a b c t x y; simp [FSymbol.gauge]⟩

end CatLib.RepD14.Symbols

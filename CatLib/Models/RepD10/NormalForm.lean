/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:19:34 +08:00
-/
module

public import CatLib.Models.RepD10.Initial
public import CatLib.Models.RepD10.Plan
public import CatLib.Models.RepD10.Pentagon
import Mathlib.Tactic.LinearCombination

/-! # Solving the pentagons of the dihedral rule of order ten

After fixing the sign and vacuum entries, triangular reconstruction
forces all remaining coefficients. One more pentagon determines the
fifth power of the marked phase.
-/

@[expose] public section
namespace CatLib.RepD10.Symbols
open FSymbol FusionMat

set_option maxHeartbeats 1500000
set_option maxRecDepth 32768

private theorem root {z : ℂ} (h : Pentagon (symbol z)) : z ^ 5 = 1 := by
  have p := h 1 1 2 2 0 0 2 0 1
  have a : symbol z 1 2 2 0 2 1 = -z ^ 3 := by
    change RootTerm.eval z (⟨-2,3⟩ : Term) / 2 = _
    norm_num
    ring
  have b : symbol z 1 2 2 1 2 0 = -z ^ 2 := by
    change RootTerm.eval z (⟨-2,2⟩ : Term) / 2 = _
    norm_num
    ring
  have c (i j k d x y) (e : numerator i j k d x y = ⟨2,0⟩) :
      symbol z i j k d x y = 1 := by norm_num [symbol,e]
  simp (disch := decide +kernel) only [Fin.sum_univ_four,(supported z).eq_zero,
    a,b,c,mul_zero,zero_add,add_zero,mul_one,one_mul] at p
  linear_combination -p

/-- In the chosen gauge all entries are determined by one fifth root. -/
theorem determined {F G : Table} (h : Coherent N F G 0) (v : Fixed F) :
    phase F ^ 5 = 1 ∧ F = symbol (phase F) := by
  have u := initial h v
  let z := phase F
  have a73 : F 3 2 3 1 3 3 = -z := by simp [z, phase, v.f222333]
  have nz : z ≠ 0 := by
    have t : F 3 2 3 1 3 3 ≠ 0 := h.2.2.1.ne_zero h.1 (by decide) (by decide) (by decide)
    simpa only [a73, neg_ne_zero] using t
  have eqn : F = symbol z := by
    apply Dihedral.Symbols.reconstruct h nz (supported _) starts solves
    simp only [seed,List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true]
    exact ⟨v.f122323, u.f123323, u.f132232, u.f132333, v.f133031, u.f212122, u.f212322,
      v.f213223, u.f222200, u.f222203, u.f222233, v.f222333, v.f223032, v.f223233,
      v.f223302, v.f232122, v.f232332, u.f232333, v.f312232, a73, v.f331103,
      v.f332123⟩
  exact ⟨root (eqn ▸ h.2.1),eqn⟩

/-- Complete unital gauge classification of the numerical pentagon. -/
theorem normalForm {F G : Table} (h : Coherent N F G 0) :
    phase F ^ 5 = 1 ∧ ∃ g : Gauge, UnitalGauge 0 g ∧ gauge g F = symbol (phase F) := by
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

end CatLib.RepD10.Symbols

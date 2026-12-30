/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:13:26 +08:00
-/
module

public import CatLib.Classification.RankFive.Lpr24.Parameters
public import CatLib.FusionCategory.FSymbol.Five.BinaryPhase

/-!
# The diagonal associator phase of LPR24

The coefficient at six copies of a three-dimensional simple is unaffected
by any rescaling of trivalent bases. Its double, at either member of the
dual pair, is a complete tensor invariant. In particular permutation of
the dual pair cannot exchange the two phases.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.Lpr24
open FSymbol Five
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096

def diagonal (F : Symbol) (i : Label) := 2 * F i i i i i i

theorem diagonal_gauge (F : Symbol) (g : Gauge) (i : Label) :
    diagonal (gauge g F) i = diagonal F i := by
  simp only [diagonal,FSymbol.gauge,Units.val_mul,Units.val_inv_eq_inv_val]
  field_simp

namespace Fixed
variable {P : Data} (h : Fixed P)
include h

theorem diagonal_eq : diagonal P.F 4 = diagonal P.F 3 := by
  change 2 * P.val 444444 = 2 * E P
  rw [h.entry 444444 (-4,0,0,0,1,0,0,0,0) (by decide +kernel)]
  norm_num [monomial,h.A_eq]

theorem diagonal_sq : diagonal P.F 3 ^ 2 = -1 := by
  change (2 * E P) ^ 2 = -1
  rw [mul_pow,h.E_sq]
  norm_num

end Fixed

theorem diagonal_eq (P : Data) : diagonal P.F 4 = diagonal P.F 3 := by
  obtain ⟨g,u,h⟩ := fixed_gauge P
  rw [← diagonal_gauge P.F g,← diagonal_gauge P.F g 3]
  exact h.diagonal_eq

theorem diagonal_sq (P : Data) : diagonal P.F 3 ^ 2 = -1 := by
  obtain ⟨g,u,h⟩ := fixed_gauge P
  rw [← diagonal_gauge P.F g]
  exact h.diagonal_sq

theorem diagonal_iff (P Q : Data) : diagonal P.F 3 = diagonal Q.F 3 ↔
    ∃ g h : Gauge, UnitalGauge 0 g ∧ UnitalGauge 0 h ∧ gauge g P.F = gauge h Q.F := by
  constructor
  · intro e
    obtain ⟨g,u,p⟩ := fixed_gauge P
    obtain ⟨j,v,q⟩ := fixed_gauge Q
    refine ⟨g,j,u,v,p.unique q ?_⟩
    have m := (diagonal_gauge P.F g 3).trans (e.trans (diagonal_gauge Q.F j 3).symm)
    exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) m
  · rintro ⟨g,j,_,_,e⟩
    rw [← diagonal_gauge P.F g,← diagonal_gauge Q.F j,e]

private theorem dual_pair (p : Equiv.Perm Label)
    (m : ∀ a b c, allows (RankFive.table .lpr24) a b c ↔
      allows (RankFive.table .lpr24) (p a) (p b) (p c)) :
    p 3 = 3 ∨ p 3 = 4 := by
  have unit : p 0 = 0 := by
    apply (by decide +kernel :
      ∀ i, (∀ j, allows (RankFive.table .lpr24) i j j) → i = 0) (p 0)
    intro j
    obtain ⟨a,rfl⟩ := p.surjective j
    exact (m 0 a a).mp ((by decide +kernel : ∀ i, allows (RankFive.table .lpr24) 0 i i) a)
  have h := (m 3 3 0).not.mp (by decide +kernel)
  rw [unit] at h
  exact (by decide +kernel :
    ∀ i, ¬ allows (RankFive.table .lpr24) i i 0 → i = 3 ∨ i = 4) _ h

/-- The phase classification for the non-self-dual dimension-24 rule. -/
def invariant : BinaryPhase (table_laws .lpr24) (-1) where
  free := by decide +kernel
  phase F := diagonal F 3
  square := diagonal_sq
  gauge_iff := diagonal_iff
  relabel P Q p g m e := by
    rw [e,diagonal_gauge]
    change diagonal Q.F (p 3) = diagonal Q.F 3
    rcases dual_pair p m with h|h
    · rw [h]
    · rw [h,diagonal_eq Q]
  map F σ := by simp [diagonal,show σ 2 = 2 by rw [show (2 : ℂ) = 1 + 1 by norm_num,map_add,map_one]]

end CatLib.RankFive.Lpr24

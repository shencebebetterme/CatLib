/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:17:18 +08:00
-/
module

public import CatLib.Classification.RankFive.Biquadratic.Candidates
public import CatLib.Classification.RankFive.Biquadratic.Cutoff

/-!
# Soundness of the biquadratic check

The trace has the form `4 + g*k`, and the sum of the multiplicities is
`(g-1)*k`. The real inequalities are compared to their integral upper and
lower roundings before applying the finite check.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.Biquadratic
set_option maxHeartbeats 750000

variable {g k A u v w : ℕ} {a b c : ℝ}

open QuarticTrace

private theorem floor32_bounds (ha : 0 < a) (au : a^2 = u) :
    (floor32 u : ℝ) ≤ 32*a ∧ 32*a < (floor32 u : ℝ) + 1 := by
  have le : (floor32 u : ℝ)^2 ≤ 1024*u := by exact_mod_cast Nat.sqrt_le' (1024*u)
  have lt : 1024*(u : ℝ) < ((floor32 u : ℝ)+1)^2 := by
    exact_mod_cast Nat.sqrt_lt'.mp (Nat.lt_succ_self (floor32 u))
  constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) (floor32 u)]

private theorem computed_check
    (tr : A = 4 + g*k) (large : 4 < A)
    (cases : g = 4 ∧ A < 68 ∨ g = 5 ∧ A < 34 ∨ g = 6 ∧ A < 22) :
    check g k = true := by
  cases k with
  | zero => simp at tr; omega
  | succ k =>
    rcases cases with ⟨rfl,lt⟩|⟨rfl,lt⟩|⟨rfl,lt⟩
    · exact List.all_eq_true.mp computed.1 k (List.mem_range.mpr (by omega))
    · exact List.all_eq_true.mp computed.2.1 k (List.mem_range.mpr (by omega))
    · exact List.all_eq_true.mp computed.2.2 k (List.mem_range.mpr (by omega))

theorem Spectrum.residual_of (e : Spectrum g g 1 A u v w a b c)
    {q α : Fin 4 → ℝ} (h : Data g g 1 A q α)
    (cases : g = 4 ∧ A < 68 ∨ g = 5 ∧ A < 34 ∨ g = 6 ∧ A < 22) :
    residual g A u v w = true := by
  obtain ⟨k,tr,val⟩ := h.trace_index
  norm_num at tr val
  have large : 4*1 ≤ A := by have := h.large; omega
  obtain ⟨uv,vw,wa⟩ := e.ordered
  have mu := mem_residues large (uv.trans (vw.trans wa)) e.squares.first e.squares.left
  have mv := mem_residues large (vw.trans wa) e.squares.second e.squares.middle
  have mw := mem_residues large wa e.squares.third e.squares.right
  obtain ⟨_,ha⟩ := floor32_bounds e.pos e.au
  obtain ⟨hb,_⟩ := floor32_bounds (e.pos.trans e.ab) e.bv
  obtain ⟨hc,hc'⟩ := floor32_bounds ((e.pos.trans e.ab).trans e.bc) e.cw
  let M := 32000*((g-1)*k)
  have eq : (M : ℝ) = 32000 * gap g g A := by rw [val]; simp [M]
  have first : M < 130*(floor32 u + 1) + 578*32*A := by
    apply Nat.cast_lt (α := ℝ) |>.mp
    push_cast
    linarith only [ha,e.ab,e.bound,e.trace,eq]
  have second : M+1156*floor32 v < 1286*(floor32 u+1)+578*32*A := by
    apply Nat.cast_lt (α := ℝ) |>.mp
    push_cast
    linarith only [ha,hb,e.bound,e.trace,eq]
  have third : floor32 v + floor32 w < 32*A+(floor32 u + 1) := by
    apply Nat.cast_lt (α := ℝ) |>.mp
    push_cast
    linarith only [ha,hb,hc,e.trace]
  have last : M+578*floor32 v < 708*(floor32 u+1)+578*(floor32 w+1) := by
    apply Nat.cast_lt (α := ℝ) |>.mp
    push_cast
    linarith only [ha,hb,hc',e.bound,eq]
  have prod : (u*v*w).sqrt^2 = u*v*w := by
    obtain ⟨t,ht⟩ := e.squares.product
    rw [ht,Nat.sqrt_eq,sq]
  unfold M at first second last
  have all := computed_check tr h.large cases
  unfold check at all
  rw [← tr] at all
  have inner := List.all_eq_true.mp all u mu
  simp only [ite_eq_left first] at inner
  have next := List.all_eq_true.mp inner v mv
  simp only [ite_eq_left (And.intro uv second)] at next
  have done := List.all_eq_true.mp next w mw
  simpa only [ite_eq_left (And.intro vw (And.intro third (And.intro last prod)))] using done

end CatLib.RankFive.Biquadratic

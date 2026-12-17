/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 02:42:58 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.HexagonPrime

/-! # The three choices of diameter in the six-point configuration -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Motion
open OrderedCover RankOneUpdate Module Sphere ColoredBraid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {I : Type*} {w : Fin 5 → I} {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (stabilizer w) V)

private def eitherWay (i j a b : Fin 6) := (i = a ∧ j = b) ∨ (i = b ∧ j = a)

private theorem options : ∀ k i j : Fin 6, i < j →
    (∀ x y : Fin 6, Apart i j x y) ∨
    eitherWay i j (k+0) (k+3) ∨
    eitherWay i j (k+1) (k+4) ∨
    eitherWay i j (k+2) (k+5) ∨
    eitherWay i j (k+1) (k+5) ∨
    eitherWay i j (k+2) (k+4) ∨
    eitherWay i j (k+0) (k+2) ∨
    eitherWay i j (k+1) (k+3) ∨
    eitherWay i j (k+0) (k+4) ∨
    eitherWay i j (k+3) (k+5) := by
  unfold Apart eitherWay
  decide

local notation "T" => chord w
local notation "σ" => ordered ρ
local notation "R" => (fun k i j : Fin 6 => chord w (k+i) (k+j))

private theorem hexagon_generated (k : Fin 6) (H : Subgroup (Pure w))
    (h0 : R k 0 3 ∈ H)
    (h1 : R k 1 4 ∈ H)
    (h2 : R k 2 5 ∈ H)
    (h3 : R k 1 5 ∈ H)
    (h4 : R k 2 4 ∈ H)
    (h5 : R k 0 2 ∈ H)
    (h6 : R k 1 3 ∈ H)
    (h7 : R k 0 4 ∈ H)
    (h8 : R k 3 5 ∈ H)
    (hc : ∀ g, Hexagon.Central g → g ∈ H) : ⊤ ≤ H := by
  apply generated
  intro i j ij
  have aux {a b : Fin 6} (h : T a b ∈ H) (e : eitherWay i j a b) : T i j ∈ H := by
    rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact h
    rw [swap]; exact h
  rcases options k i j ij with e|e|e|e|e|e|e|e|e|e
  · apply hc
    intro g
    have le : ⊤ ≤ Subgroup.centralizer {T i j} := by
      apply generated
      exact fun x y _ => Subgroup.mem_centralizer_singleton_iff.mpr (separated w (e x y)).symm.eq
    exact (Subgroup.mem_centralizer_singleton_iff.mp (le (Subgroup.mem_top g))).symm
  · exact aux h0 e
  · exact aux h1 e
  · exact aux h2 e
  · exact aux h3 e
  · exact aux h4 e
  · exact aux h5 e
  · exact aux h6 e
  · exact aux h7 e
  · exact aux h8 e

theorem hexagon_action (k : Fin 6)
    (ns : ∀ i j, Chords.Required 5 i j False → ¬ Scalar (ρ (Hexagon.loop w i j))) :
    HexagonAction (ordered ρ) (R k 0 3) (R k 1 4) (R k 2 5) (R k 1 5) (R k 2 4) (R k 0 2) (R k 1 3) (R k 0 4) (R k 3 5) where
  gen := hexagon_generated k
  ua := (separated w (by unfold Apart; fin_cases k <;> decide)).map (σ)
  va := (separated w (by unfold Apart; fin_cases k <;> decide)).map (σ)
  sa := (separated w (by unfold Apart; fin_cases k <;> decide)).map (σ)
  ta := (separated w (by unfold Apart; fin_cases k <;> decide)).map (σ)
  vb := (separated w (by unfold Apart; fin_cases k <;> decide)).map (σ)
  sb := (separated w (by unfold Apart; fin_cases k <;> decide)).map (σ)
  uc := (separated w (by unfold Apart; fin_cases k <;> decide)).map (σ)
  tc := (separated w (by unfold Apart; fin_cases k <;> decide)).map (σ)
  xy := (separated w (by unfold Apart; fin_cases k <;> decide)).map (σ)
  xb := (separated w (by unfold Apart; fin_cases k <;> decide)).map (σ)
  xc := (separated w (by unfold Apart; fin_cases k <;> decide)).map (σ)
  vx := (separated w (by unfold Apart; fin_cases k <;> decide)).map (σ)
  tx := (separated w (by unfold Apart; fin_cases k <;> decide)).map (σ)
  uy := (separated w (by unfold Apart; fin_cases k <;> decide)).map (σ)
  sy := (separated w (by unfold Apart; fin_cases k <;> decide)).map (σ)
  rel := (cyclic w (i := k+0) (j := k+1) (k := k+2) (l := k+3) (m := k+5)
    (by unfold Circle; fin_cases k <;> decide)).2.2.2.2.2
  nx := ns (min (k+1) (k+5)).val (max (k+1) (k+5)).val
    (by fin_cases k <;> unfold Chords.Required Chords.Proper <;> decide)
  nu := ns (min (k+0) (k+2)).val (max (k+0) (k+2)).val
    (by fin_cases k <;> unfold Chords.Required Chords.Proper <;> decide)
  nv := ns (min (k+1) (k+3)).val (max (k+1) (k+3)).val
    (by fin_cases k <;> unfold Chords.Required Chords.Proper <;> decide)
  ns := ns (min (k+0) (k+4)).val (max (k+0) (k+4)).val
    (by fin_cases k <;> unfold Chords.Required Chords.Proper <;> decide)
  nt := ns (min (k+3) (k+5)).val (max (k+3) (k+5)).val
    (by fin_cases k <;> unfold Chords.Required Chords.Proper <;> decide)

theorem diameter [FiniteDimensional ℂ V] (irr : (ordered ρ).IsIrreducible)
    (prime : (finrank ℂ V).Prime) (inf : ¬ FiniteLineOrbit ρ)
    (ns : ∀ i j, Chords.Required 5 i j False → ¬ Scalar (ρ (Hexagon.loop w i j)))
    {i j : ℕ} (hi : j = i+3) (hj : j ≤ 5) : ¬ Regular (ρ (Hexagon.loop w i j)) := by
  let k : Fin 6 := ⟨i,by omega⟩
  have h := (hexagon_action ρ k ns).not_regular irr prime
    (fun h => inf (finite_line_of_kernel ρ (perm w) h))
  subst j
  have small : i ≤ 2 := by omega
  interval_cases i <;> exact h

end CatLib.Frobenius.External.Motion

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 19:14:45 +08:00
-/
module

public import CatLib.Models.WZW.ExceptionalFour.SelfDual
public import CatLib.Models.WZW.ExceptionalFour.Paths
public import CatLib.FusionCategory.BraidedOperator.ChannelTrace
public import CatLib.FusionCategory.BraidedOperator.Transpose

/-! # First moments and transposition of the two exceptional channels

The vacuum and vector projections satisfy the trace identities for the
annular path matrices. The two intermediate projections can be exchanged
inside the vacuum compression by transposing all three factors.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.ExceptionalFour
open CategoryTheory MonoidalCategory FusionCenter BraidedOperator
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

/-- Weighted column trace for any summand of the vector square. -/
theorem trace_attach {s : Label} (t : Retract (X s) (V ⊗ V)) (i : Path) :
    (∑ a, D a * mat a (attach (proj t)) i i) * D 1 =
      (dim s : ℂ) * D (pathTarget i) := by
  have h := channel_trace_sum R (proj t) (P i) (fun a => X (target a))
    (fun a => ι a i) (fun a => π a i) (fun a => mat a (attach (proj t)) i i)
    (sum_return i) (fun a => mat_smul a (attach (proj t)) i i)
  simp only [tr_id,tr_proj,P] at h
  exact h

/-- Only the component at ρ occurs in the vacuum projection. -/
theorem trace0 (i : Path) : D 6 * mat 6 E0 i i * D 1 = D (pathTarget i) := by
  have h := trace_attach vacuum i
  change (∑ a, D a * mat a E0 i i) * D 1 = (dim empty : ℂ) * D (pathTarget i) at h
  rw [Finset.sum_eq_single (6 : Target),dim_empty,Complex.ofReal_one,one_mul] at h
  · exact h
  · intro a _ ha
    simp [mat_E0_zero a ha]
  · simp

/-- For the vector projection, its dimension cancels the common factor. -/
theorem trace1 (i : Path) : ∑ a, D a * mat a E1 i i = D (pathTarget i) := by
  have nz : D 1 ≠ 0 := Complex.ofReal_ne_zero.mpr (dim_pos _).ne'
  apply mul_right_cancel₀ nz
  rw [mul_comm (D (pathTarget i))]
  exact trace_attach middle i

/-- The vacuum part of the triple tensor product is simple. Its
compressed scalar is invariant under reversal of the two paths. -/
theorem sandwich_symm (i j : Path) :
    E0 ≫ p i ≫ E1 ≫ p j ≫ E0 = E0 ≫ p j ≫ E1 ≫ p i ≫ E0 := by
  let : Simple (X empty ⊗ Y) := Simple.of_iso (whiskerRightIso unitIso Y ≪≫ λ_ Y)
  exact Transpose.triple_sandwich (selfDual vector) (selfDual vector) (selfDual rho)
    (selfDual empty) (selfDual vector) (selfDual (nb i)) (selfDual (nb j))
    ((vector_fusion vector empty).trans (ite_eq_left (by decide)))
    ((vector_fusion vector vector).trans (ite_eq_left (by decide)))
    ((vector_fusion rho (nb i)).trans (ite_eq_left (adj_nb i)))
    ((vector_fusion rho (nb j)).trans (ite_eq_left (adj_nb j)))
    vacuum middle (part i) (part j)

end CatLib.WZW.ExceptionalFour

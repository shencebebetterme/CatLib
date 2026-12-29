/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:57:45 +08:00
-/
module

public import CatLib.NumberTheory.CongruenceProjection.Centered
public import CatLib.NumberTheory.CongruenceProjection.Quadratic
public import CatLib.Modular.GaloisSecond

/-! # The two coefficient estimates in the original congruence action -/

@[expose] public section
noncomputable section
open CatLib.CongruenceProjection
open scoped MatrixGroups InnerProductSpace

variable {N : ℕ} [NeZero N] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {ρ : SL(2,ZMod N) →* (V ≃ₗᵢ[ℂ] V)} {v w : V}
local notation "S" => ρ (inversion (ZMod N))

example {χ : DirichletCharacter ℂ N} (hv : UpperType ρ χ 1 v) (hw : UpperType ρ χ⁻¹ 1 w)
    (nv : ‖v‖ = 1) (nw : ‖w‖ = 1) (even : χ.Even)
    (quad : ∀ u, (χ.toUnitHom u)^2 = 1) (moves : ∃ u, χ.toUnitHom u ≠ 1)
    (hc : χ.conductor = 5) :
    |4 * (inner ℂ w (S v)).re + (inner ℂ w (S (ρ (upper 2) (S v)))).re| ≤ 3 / Real.sqrt 5 := by
  have joint := hv.joint_bound hw
  simp only [nv, nw, mul_one] at joint
  exact (joint_quadratic χ joint even quad moves).2.2.2.2 hc

example (hv : UpperType ρ 1 2 v) (sw : S w = w) (tw : ρ (upper 2) w = w)
    {t Q : ℝ} (nv : ‖v‖^2 = 4) (nw : ‖w‖^2 = 5) (dot : (inner ℂ w v).re = 4)
    (sv : (inner ℂ v (S v)).re = 4*t) (rv : (inner ℂ v (S (ρ (upper 2) (S v)))).re = 4*Q) :
    2 * |t-4/5| + 3/5 ≤ Q := by
  have h := hv.centered_bound sw tw (by norm_num) (by norm_num) nv nw dot sv rv
  linarith only [h.2]

#print axioms UpperType.joint_bound
#print axioms UpperType.centered_bound
#print axioms joint_quadratic
#print axioms CongruenceMatrices.galois_second_fixed

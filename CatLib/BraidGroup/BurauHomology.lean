/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.BraidGroup.BurauFamily
public import CatLib.LinearAlgebra.ScalarPower
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-! # Hyperbolic three-braids in high-order Burau specializations
-/

@[expose] public section
noncomputable section
namespace CatLib.ArtinBraid.Burau
open Matrix

theorem matrix_three {k : Type*} [Field k] (v : kˣ) (i : Fin 2) :
    matrix v 3 (generator 3 i) =
      if i = 0 then !![-(v : k)^2,0; -(v : k),1] else !![1,-(v : k);0,-(v : k)^2] := by
  ext j l
  rw [matrix_generator]
  fin_cases i <;> fin_cases j <;> fin_cases l <;> simp [changeVector]

/-- Integral homology action of the three-strand braid group. We use
a lower unipotent for the first generator and an upper one for the second. -/
def homology : GroupOn 3 →* Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  lift (n := 3) (fun i => if i = 0 then ⟨!![1,0; -1,1],by decide⟩
    else ⟨!![1,1; 0,1],by decide⟩)
    (by intro i j h; omega)
    (by
      intro i j h
      fin_cases i <;> fin_cases j <;> first | omega | decide)

private def homologyC : GroupOn 3 →* Matrix (Fin 2) (Fin 2) ℂ :=
  (Int.castRingHom ℂ).mapMatrix.toMonoidHom.comp
    (Matrix.SpecialLinearGroup.coeMonoidHom.comp homology)

private def D : Matrix (Fin 2) (Fin 2) ℂ := !![1,0;0,Complex.I]

/-- At the Burau parameter −1, a diagonal basis change recovers the
integral homology action. -/
theorem matrix_I_intertwine (g : GroupOn 3) :
    matrix Complex.unitI 3 g * !![1,0;0,Complex.I] =
      !![1,0;0,Complex.I] * (homology g).val.map (Int.castRingHom ℂ) := by
  have gen (i : Fin (3-1)) :
      matrix Complex.unitI 3 (generator 3 i) * D = D * homologyC (generator 3 i) := by
    change _ = D * (homology (generator 3 i)).val.map (Int.castRingHom ℂ)
    unfold homology
    rw [lift_generator,matrix_three]
    ext a b
    fin_cases i <;> fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply,Fin.sum_univ_two,D,Complex.unitI,
        Complex.I_sq]
  refine induction_generators (P := fun x =>
    matrix Complex.unitI 3 x * D = D * homologyC x) ?_ ?_ gen ?_ g
  · simp
  · intro a b ha hb
    rw [map_mul,map_mul,Matrix.mul_assoc,hb,← Matrix.mul_assoc,ha,Matrix.mul_assoc]
  · intro i
    exact (Matrix.intertwine_right_inv (gen i).symm (by rw [← map_mul,mul_inv_cancel,map_one])
      (by rw [← map_mul,inv_mul_cancel,map_one])).symm

theorem matrix_I_trace_det (g : GroupOn 3) :
    (matrix Complex.unitI 3 g).trace = ((homology g).val.trace : ℂ) ∧
      (matrix Complex.unitI 3 g).det = 1 := by
  have e := matrix_I_intertwine g
  constructor
  · have e₀ := congrArg (fun M => M 0 0) e
    have e₁ := congrArg (fun M => M 1 1) e
    simp only [Matrix.mul_apply,Fin.sum_univ_two] at e₀ e₁
    simp at e₀ e₁
    rw [mul_comm, mul_right_inj' Complex.I_ne_zero] at e₁
    simp [Matrix.trace_fin_two,e₀,e₁]
  · have hd := congrArg Matrix.det e
    rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_fin_two_of,
      ← RingHom.mapMatrix_apply, ← RingHom.map_det, (homology g).property] at hd
    simpa using hd

/-- Every three-braid with hyperbolic integral homology action has infinite
projective order in the Burau action at every primitive parameter of
sufficiently large order. -/
theorem eventually_infinite_order_of_hyperbolic (g : GroupOn 3)
    (h : 2 < |(homology g).val.trace|) :
    ∀ᶠ p : ℕ in Filter.atTop, ∀ v : ℂˣ, IsPrimitiveRoot (v:ℂ) p →
      ¬IsOfFinOrder ((projective v 3).conjugation (projective v 3) g) := by
  refine eventually_infinite_order g ?_
  obtain ⟨ht,hd⟩ := matrix_I_trace_det g
  rw [ht,hd,norm_one,mul_one,Fintype.card_fin]
  norm_num only [Nat.reduceSub,Nat.cast_ofNat]
  have hh : (2:ℝ) < ‖((homology g).val.trace : ℂ)‖ := by
    rw [Complex.norm_intCast]
    exact_mod_cast h
  simpa only [show (2:ℝ)^2 = 4 by norm_num] using pow_lt_pow_left₀ hh (by norm_num) (show (2 : ℕ) ≠ 0 by decide)

end CatLib.ArtinBraid.Burau

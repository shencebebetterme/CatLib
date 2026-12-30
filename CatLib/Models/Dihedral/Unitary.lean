/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:23:22 +08:00
-/
module

public import CatLib.Models.Dihedral.Symbols
public import CatLib.FusionCategory.FSymbol.NormalForm
public import CatLib.FusionCategory.Matrix.HilbertModel

/-! # Unitary bases for dihedral fusion rules

The dual basis is a weighted conjugate transpose. Giving a trivalent
vertex squared length two when both inputs are doublets and one
otherwise realizes precisely the ratio of intermediate lengths.
This works uniformly for every allowed root of unity.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory CatLib FSymbol
open scoped ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1150000
set_option synthInstance.maxSize 4096

namespace FSymbol.RootTerm

variable {m : ℕ} [NeZero m]

theorem conj_pow {z : ℂ} (hz : z ^ m = 1) (p : Fin m) :
    conj (z ^ p.val) = z ^ (-p).val := by
  have e := eval_mul hz (⟨1,p⟩ : RootTerm m) ⟨1,-p⟩
  have ne : z ^ p.val * z ^ (-p).val = 1 := by simpa [mul] using e.symm
  rw [map_pow,← Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one hz (NeZero.ne m)),
    inv_pow]
  exact inv_eq_of_mul_eq_one_right ne

theorem eval_bar {z : ℂ} (hz : z ^ m = 1) (a : RootTerm m) :
    eval z a.bar = conj (eval z a) := by
  rw [eval,eval,bar,map_mul,conj_pow hz]
  simp

end FSymbol.RootTerm

namespace CatLib.Dihedral.Symbols
variable {r m : ℕ} [NeZero r] [NeZero m]

def scale (a b _ : Fin r) : ℂˣ :=
  if 2 ≤ a.val ∧ 2 ≤ b.val then
    Units.mk0 (↑(Real.sqrt 2) : ℂ)
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by norm_num : (0:ℝ) < 2)).ne')
  else 1

omit [NeZero r] in
theorem scale_sq (a b c : Fin r) :
    conj (scale a b c : ℂ) * (scale a b c : ℂ) = (weight a b c : ℂ) := by
  unfold scale weight
  split
  · rw [Units.val_mk0,Complex.conj_ofReal,← Complex.ofReal_mul,
      Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  · simp

theorem unital : UnitalGauge (0 : Fin r) scale := by
  intro a
  simp [scale]

variable {A B : RootTerm.Table r m}

omit [NeZero r] in
theorem weighted {z : ℂ} (hz : z ^ m = 1) (h : Weighted A B)
    (a b c t x y : Fin r) :
    conj (evaluate A z a b c t x y) * weight a b x * weight x c t =
      evaluate B z a b c t y x * weight b c y * weight a y t := by
  obtain ⟨p,q⟩ := h a b c t x y
  have e := congrArg (Int.cast : ℤ → ℂ) p
  simp only [Int.cast_mul] at e
  rw [evaluate_apply,evaluate_apply,map_div₀,map_ofNat,← RootTerm.eval_bar hz,
    RootTerm.eval,RootTerm.eval,q,RootTerm.bar]
  dsimp
  linear_combination (z ^ (-(A a b c t x y).p).val / 2) * e

variable {N : Fin r → Fin r → Fin r → Prop} [∀ i j k, Decidable (N i j k)]

/-- The trivalent gauge is independent of the selected root. -/
theorem unitary_of_weighted {C : Type*} [Category* C] [FusionCategory ℂ C]
    {z : ℂ} (P : FSymbol.Realization ℂ C N) {ε : 𝟙_ C ≅ P.X 0}
    (u : P.IsUnital 0 ε) (gen : P.Generates)
    (eq : P.fSymbol = evaluate A z)
    (h : FusionMat.Coherent N (evaluate A z) (evaluate B z) 0)
    (hz : z ^ m = 1) (w : Weighted A B) (self : ∀ i, N i i 0)
    (f : ∀ i, A i i i i 0 0 = ⟨if i.val < 2 then 2 else 1,0⟩)
    (g : ∀ i, B i i i i 0 0 = ⟨if i.val < 2 then 2 else 1,0⟩) :
    Nonempty (GradedHilbert.UnitaryModel C) := by
  have b : (P.rescale scale).fSymbol = gauge scale (evaluate A z) := by
    rw [P.rescale_fSymbol,eq]
  refine (P.rescale scale).unitaryModel_of_adjoint (u.rescale P unital)
    (gen.rescale scale) b (h.rescale unital) ?_
    (gaugeInverse_eq_star scale _ scale_sq (weighted hz w))
  exact h.rigid_rescale id (fun _ => rfl) self
    (fun x => if x.val < 2 then 1 else 2) (vacuum z f) (vacuum z g) unital

/-- A normal form with weighted inverse table has a unitary model.
Only the forward vacuum entries need checking. Their nonvanishing forces
self-duality by support, and the weights give the inverse entries. -/
theorem Weighted.unitary (w : Weighted A B)
    (h : ∀ {z : ℂ}, z ^ m = 1 → FusionMat.Coherent N (evaluate A z) (evaluate B z) 0)
    (f : ∀ i, A i i i i 0 0 = ⟨if i.val < 2 then 2 else 1,0⟩)
    {C : Type*} [Category* C] [FusionCategory ℂ C]
    (P : NormalForm ℂ N 0 (fun z : {z : ℂ // z ^ m = 1} => evaluate A z) C) :
    Nonempty (GradedHilbert.UnitaryModel C) := by
  have hp := h P.parameter.property
  obtain ⟨self,g⟩ := w.vacuum_data hp f
  exact unitary_of_weighted P.basis P.unital P.generates P.assoc hp P.parameter.property w self f g

end CatLib.Dihedral.Symbols

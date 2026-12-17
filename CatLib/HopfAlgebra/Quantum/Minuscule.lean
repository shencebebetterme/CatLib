/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 17:40:52 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.Presentation
public import Mathlib.LinearAlgebra.StdBasis

/-! # The minuscule orbit representation

An orbit is recorded by its distinct integral weights and the simple
reflections. The string bound says that each simple-coroot coordinate
is `-1`, `0` or `1`. Hence the raising and lowering operators have
square zero. We check the full quantum Serre relations, including the
cases of multiple bonds, for every admissible parameter.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup
set_option backward.isDefEq.respectTransparency false

/-- Weights with one-step strings, stable under all simple reflections. -/
structure MinusculeOrbit {ι : Type*} (A : Matrix ι ι ℤ) (Ω : Type*) where
  label : Ω ↪ (ι → ℤ)
  reflect : ι → Ω → Ω
  coord (i : ι) (a : Ω) (j : ι) :
    label (reflect i a) j = label a j - label a i * A j i
  bound (a : Ω) (i : ι) : -1 ≤ label a i ∧ label a i ≤ 1

namespace MinusculeOrbit
variable {ι Ω : Type*} {A : Matrix ι ι ℤ} (p : MinusculeOrbit A Ω)
  (k : Type*) [Field k] [Fintype Ω]

/-- The partial permutation at node `i`. Choose coordinate `-1` for
raising, `1` for lowering. -/
def step (r : ℤ) (i : ι) : Module.End k (Ω → k) :=
  (Pi.basisFun k Ω).constr k fun a =>
    if p.label a i = r then Pi.basisFun k Ω (p.reflect i a) else 0

theorem step_basis (r : ℤ) (i : ι) (a : Ω) :
    p.step k r i (Pi.basisFun k Ω a) =
      if p.label a i = r then Pi.basisFun k Ω (p.reflect i a) else 0 :=
  (Pi.basisFun k Ω).constr_basis k _ _

private theorem commute {i j : ι} (h : A i j = 0) (g : A j i = 0) (r s : ℤ) :
    p.step k r i * p.step k s j = p.step k s j * p.step k r i := by
  have e (a : Ω) : p.reflect i (p.reflect j a) = p.reflect j (p.reflect i a) := by
    apply p.label.injective
    funext l
    simp only [p.coord, h, g, mul_zero, sub_zero]
    ring
  apply (Pi.basisFun k Ω).ext
  intro a
  simp only [Module.End.mul_apply, step_basis, apply_ite, map_zero, p.coord, h, g, e,
    mul_zero, sub_zero]
  split_ifs <;> rfl

variable {k} (D : Datum k ι) (o : MinusculeOrbit D.A Ω)

omit [Fintype Ω] in
theorem coord_self (i : ι) (a : Ω) :
    o.label (o.reflect i a) i = -o.label a i := by
  rw [o.coord, D.diag]; ring

omit [Fintype Ω] in
theorem reflect_twice (i : ι) (a : Ω) : o.reflect i (o.reflect i a) = a := by
  apply o.label.injective
  funext j
  rw [o.coord, coord_self, o.coord]
  ring

theorem step_sq (i : ι) (r : ℤ) (hr : r ≠ 0) : o.step k r i ^ 2 = 0 := by
  rw [sq]
  apply (Pi.basisFun k Ω).ext
  intro a
  rw [Module.End.mul_apply, step_basis, LinearMap.zero_apply]
  split
  · rw [step_basis, coord_self, ite_eq_right (by omega)]
  · rw [map_zero]

private theorem off_symm {i j : ι} (h : D.A i j = 0) : D.A j i = 0 := by
  have e := D.symm i j
  rw [h, mul_zero] at e
  exact (mul_eq_zero.mp e.symm).resolve_left (by exact_mod_cast (D.pos j).ne')

theorem cross {i j : ι} (hij : i ≠ j) :
    o.step k (-1) i * o.step k 1 j = o.step k 1 j * o.step k (-1) i := by
  by_cases h : D.A i j = 0
  · exact o.commute k h (off_symm D h) _ _
  have hi := (D.offDiag_nonpos i j hij).lt_of_ne h
  have hj := (D.offDiag_nonpos j i hij.symm).lt_of_ne (mt (off_symm D) h)
  apply (Pi.basisFun k Ω).ext
  intro a
  have ha := o.bound a i
  have hb := o.bound a j
  simp only [Module.End.mul_apply, step_basis, apply_ite, map_zero, o.coord]
  split_ifs <;> first | rfl | (simp_all only [one_mul, neg_one_mul]; omega)

private theorem step_triple {i j : ι} (h : D.A i j = -1) (r : ℤ) (hr : r ≠ 0) :
    o.step k r i * o.step k r j * o.step k r i = 0 := by
  apply (Pi.basisFun k Ω).ext
  intro a
  rw [Module.End.mul_apply, step_basis, LinearMap.zero_apply]
  split
  next ha =>
    rw [Module.End.mul_apply, step_basis]
    split
    next hb =>
      rw [step_basis, o.coord, coord_self, ha, hb, h, ite_eq_right (by omega)]
    · rw [map_zero]
  · rw [map_zero]

/-- The multiple-bond cases follow from square zero. For a single bond
the remaining middle term vanishes because the third step is forbidden. -/
theorem step_serre {i j : ι} (hij : i ≠ j) (r : ℤ) (hr : r ≠ 0) :
    serre (D.param i) (D.mult i j) (o.step k r i) (o.step k r j) = 0 := by
  have m := D.neg_mult hij
  by_cases h : D.mult i j = 0
  · have e : D.A i j = 0 := by omega
    rw [h, serre, adString_succ, adString_zero, bracket, o.commute k e (off_symm D e)]
    simp
  rw [serre_expansion]
  refine Finset.sum_eq_zero fun l _ => ?_
  have hs := o.step_sq D i r hr
  by_cases h₁ : 2 ≤ D.mult i j + 1 - l
  · rw [pow_eq_zero_of_le h₁ hs, zero_mul, zero_mul, smul_zero]
  by_cases h₂ : 2 ≤ l
  · rw [pow_eq_zero_of_le h₂ hs, mul_zero, smul_zero]
  rw [show D.mult i j + 1 - l = 1 by omega, show l = 1 by omega, pow_one (o.step k r i),
    o.step_triple D (by omega) r hr, smul_zero]

/-- The toral operator with eigenvalues `qᵢ^{±μᵢ}`. -/
def diagonal (i : ι) (q : kˣ) : Module.End k (Ω → k) :=
  (Pi.basisFun k Ω).constr k fun a => weight q (o.label a i) • Pi.basisFun k Ω a

theorem diagonal_basis (i : ι) (q : kˣ) (a : Ω) :
    o.diagonal D i q (Pi.basisFun k Ω a) = weight q (o.label a i) • Pi.basisFun k Ω a :=
  (Pi.basisFun k Ω).constr_basis k _ _

private theorem diagonal_inv (i : ι) (q : kˣ) :
    o.diagonal D i q * o.diagonal D i q⁻¹ = 1 := by
  apply (Pi.basisFun k Ω).ext
  intro a
  rw [Module.End.mul_apply, diagonal_basis, map_smul, diagonal_basis,
    smul_smul, weight_inv, ← weight_add, neg_add_cancel, weight_zero,
    one_smul, Module.End.one_apply]

private theorem diagonal_step (i j : ι) (r : ℤ) :
    o.diagonal D i (D.param i) * o.step k r j =
      weight (D.param i) (-(r * D.A i j)) • (o.step k r j * o.diagonal D i (D.param i)) := by
  apply (Pi.basisFun k Ω).ext
  intro a
  rw [Module.End.mul_apply, LinearMap.smul_apply, Module.End.mul_apply,
    diagonal_basis, map_smul, step_basis]
  split
  next h =>
    rw [diagonal_basis, o.coord, h, smul_smul, ← weight_add, sub_eq_neg_add]
  · simp

private theorem commutator (i : ι) :
    o.step k (-1) i * o.step k 1 i - o.step k 1 i * o.step k (-1) i =
      D.coeff i • (o.diagonal D i (D.param i) - o.diagonal D i (D.param i)⁻¹) := by
  have hn : (D.param i : k) - (D.param i : k)⁻¹ ≠ 0 := sub_ne_zero.mpr (D.admissible i)
  apply (Pi.basisFun k Ω).ext
  intro a
  have b := o.bound a i
  simp only [LinearMap.smul_apply, LinearMap.sub_apply, Module.End.mul_apply, diagonal_basis,
    step_basis, apply_ite, map_zero, o.coord_self D, o.reflect_twice D, weight_inv]
  rcases (show o.label a i = -1 ∨ o.label a i = 0 ∨ o.label a i = 1 by omega) with h | h | h
  · simp only [h, neg_neg, weight_eq, zpow_neg, zpow_one, ← sub_smul, Datum.coeff,
      smul_smul, ← neg_sub (D.param i : k) _, mul_neg, inv_mul_cancel₀ hn]
    norm_num
  · simp [h]
  · simp only [h, weight_eq, zpow_neg, zpow_one, ← sub_smul, Datum.coeff,
      smul_smul, inv_mul_cancel₀ hn]
    norm_num

/-- The action of the four generator families on the orbit basis. -/
def generator : Generator ι → Module.End k (Ω → k)
  | .E i => o.step k (-1) i
  | .F i => o.step k 1 i
  | .K i => o.diagonal D i (D.param i)
  | .Kinv i => o.diagonal D i (D.param i)⁻¹

/-- The orbit action satisfies all Drinfeld–Jimbo relations. -/
theorem relations : Relations D (o.generator D) where
  inv_right i := o.diagonal_inv D i (D.param i)
  inv_left i := by simpa [generator] using o.diagonal_inv D i (D.param i)⁻¹
  torus i j := by
    apply (Pi.basisFun k Ω).ext
    intro a
    simp only [generator, Module.End.mul_apply, diagonal_basis, map_smul, smul_smul]
    rw [mul_comm]
  pos i j := by simpa [generator, Datum.w] using o.diagonal_step D i j (-1)
  neg i j := by
    rw [D.w_inv, weight_inv]
    simpa [generator] using o.diagonal_step D i j 1
  comm i := o.commutator D i
  cross _ _ h := o.cross D h
  serreE _ _ h := o.step_serre D h (-1) (by decide)
  serreF _ _ h := o.step_serre D h 1 one_ne_zero

/-- The representation works both generically and at any admissible parameter. -/
def action : U D →ₐ[k] Module.End k (Ω → k) := lift D _ (o.relations D)

@[simp] theorem action_gen (i : Generator ι) :
    o.action D (gen D i) = o.generator D i := lift_gen _ _ _ _

end MinusculeOrbit
end CatLib.QuantumGroup

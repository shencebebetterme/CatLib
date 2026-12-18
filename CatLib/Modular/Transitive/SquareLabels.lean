/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 03:24:05 +08:00
-/
module

public import CatLib.NumberTheory.PrimeFourier.Vanishing

/-! # Recovering the sine diagonal from split torus traces -/

@[expose] public section
noncomputable section
namespace CatLib.Transitive
open AddChar
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false

structure SquareLabels {I : Type*} {p : ℕ} (u : I) (x : I → ZMod p) : Prop where
  two : (2:ZMod p) ≠ 0
  inj : Function.Injective x
  unit : x u = 1
  root : ∀ i, ∃ v : (ZMod p)ˣ, x i = (v:ZMod p)^2
  hit : ∀ v : (ZMod p)ˣ, ∃ i, x i = (v:ZMod p)^2

variable {I : Type*} [Fintype I] {p : ℕ} [Fact p.Prime] {u : I} {x : I → ZMod p}
namespace SquareLabels
variable (h : SquareLabels u x)
include h

omit [Fintype I] in
theorem nonzero (i : I) : x i ≠ 0 := by
  obtain ⟨v,e⟩ := h.root i
  exact e.symm ▸ pow_ne_zero _ v.ne_zero

omit [Fintype I] in
theorem neq {i : I} (ne : i ≠ u) : x i ≠ 1 := fun e => ne (h.inj (e.trans h.unit.symm))

theorem perm (v : (ZMod p)ˣ) : ∃ g : Equiv.Perm I, ∀ i, x (g i) = (v:ZMod p)^2*x i := by
  have ex (i : I) : ∃ j, x j = (v:ZMod p)^2*x i := by
    obtain ⟨w,ew⟩ := h.root i
    rw [ew,← mul_pow,← Units.val_mul]
    exact h.hit _
  choose g e using ex
  have inj : Function.Injective g := by
    intro a b eq
    exact h.inj (mul_left_cancel₀ (pow_ne_zero 2 v.ne_zero)
      ((e a).symm.trans ((congrArg x eq).trans (e b))))
  exact ⟨Equiv.ofBijective g (⟨inj,Finite.surjective_of_injective inj⟩),e⟩

def splitValue (x : I → ZMod p) (i : I) := 2 * (x i + 1) / (x i - 1)

omit [Fintype I] in
theorem sep : Function.Injective (fun i : {i // i ≠ u} => splitValue x i.val) := by
  intro i j e
  have eq := (div_eq_div_iff (sub_ne_zero.mpr (h.neq i.2)) (sub_ne_zero.mpr (h.neq j.2))).mp e
  apply Subtype.ext
  apply h.inj
  have z : 2 * 2 * (x j.val - x i.val) = 0 := by linear_combination eq
  exact (sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left (mul_ne_zero h.two h.two))).symm

omit [Fintype I] in
theorem split {i : I} (ne : i ≠ u) :
    ∃ v : (ZMod p)ˣ, v^2 ≠ 1 ∧ splitValue x i = (v:ZMod p) + (↑v⁻¹:ZMod p) := by
  obtain ⟨w,ew⟩ := h.root i
  let y := (w:ZMod p)
  have ny : y^2 ≠ 1 := ew ▸ h.neq ne
  have left : y+1 ≠ 0 := by
    intro e
    exact ny (by rw [eq_neg_of_add_eq_zero_left e,neg_sq,one_pow])
  have right := sub_ne_zero.mpr (show y ≠ 1 from fun e => ny (by rw [e,one_pow]))
  let v := Units.mk0 ((y+1)/(y-1)) (div_ne_zero left right)
  have vi : (↑v⁻¹:ZMod p) = (y-1)/(y+1) := by
    rw [Units.val_inv_eq_inv_val];exact inv_div ..
  refine ⟨v,fun e => ?_,?_⟩
  · have z : ((y+1)/(y-1))^2 = 1 := congrArg Units.val e
    rw [div_pow,div_eq_one_iff_eq (pow_ne_zero _ right)] at z
    exact (mul_ne_zero (mul_ne_zero h.two h.two) w.ne_zero) (show 2*2*y = 0 by linear_combination z)
  · rw [vi,splitValue,ew]
    change 2*(y^2+1)/(y^2-1) = (y+1)/(y-1)+(y-1)/(y+1)
    rw [show y^2-1 = (y+1)*(y-1) by ring]
    field_simp
    ring

variable {ψ : AddChar (ZMod p) ℂ}

theorem sine_zero (ψ : AddChar (ZMod p) ℂ) {i : I} (ne : i ≠ u) :
    ∑ j, ψ (splitValue x i * x j) * (ψ (2*x j) - ψ (-(2*x j))) = 0 := by
  obtain ⟨v,ev⟩ := h.root i
  obtain ⟨g,hg⟩ := h.perm v
  have a : splitValue x i + 2 = (splitValue x i - 2) * x i := by
    unfold splitValue
    have nz := sub_ne_zero.mpr (h.neq ne)
    field_simp
    ring
  simp_rw [mul_sub,← map_add_eq_mul,← sub_eq_add_neg,← add_mul,← sub_mul]
  rw [Finset.sum_sub_distrib,sub_eq_zero]
  apply Fintype.sum_equiv g
  intro j
  rw [hg,a,ev,mul_assoc]

theorem diagonal (prim : IsPrimitiveRoot (ψ 1) p) (d : I → ℂ) (vac : d u = 1)
    (vanish : ∀ i, i ≠ u → ∑ j, ψ (splitValue x i * x j) * d j = 0) (i : I) :
    d i * (ψ 2 - ψ (-2)) = ψ (2*x i) - ψ (-(2*x i)) := by
  have eq := PrimeFourier.unique prim u (fun i => splitValue x i.val) x h.sep h.inj
    (fun j => d j * (ψ 2 - ψ (-2))) (fun j => ψ (2*x j) - ψ (-(2*x j)))
    (by rw [vac,h.unit,mul_one,one_mul])
    (by intro j; simp_rw [← mul_assoc];rw [← Finset.sum_mul,vanish _ j.2,zero_mul])
    (fun j => h.sine_zero ψ j.2)
  exact congrFun eq i

end SquareLabels

end CatLib.Transitive

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 23:29:37 +08:00
-/
module

public import CatLib.Modular.WZW.OddOrthogonal.VectorEdges
public import CatLib.Models.WZW.Fields.TypeBVector
public import CatLib.Models.WZW.Fields.TypeBSector

/-! # Orthogonal graph parameters at level 2n+1 -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeB
open DynkinType OrthogonalDiagram YoungDiagram
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {n : ℕ} (hn : 2 ≤ n)
local notation "T" => B n hn
local notation "K" => 2*n+1
local notation "L" => Weight (T) (K)
local notation "U" => spinNode hn
local notation "i₀" => (⟨0,by omega⟩ : Fin n)
local notation "i₁" => (⟨1,by omega⟩ : Fin n)
local notation "V" => vector hn (k:=K) (by omega)
local notation "O" => Weight.vacuum (T) (K)
variable {a b : TensorWeight hn}
local notation "A" => Subtype.val (diagrams hn a)
local notation "B'" => Subtype.val (diagrams hn b)
local notation "R" => vector hn (k:=1) le_rfl
local notation "F" => Corner.along (R) (K)
local notation "q" => halfStep hn (K)
local notation "κ" => shiftedLevel (T) (K)
open Real

theorem odd_shift : κ = 4*n := by
  rw [shiftedLevel,dualCoxeter_B]
  omega

theorem odd_root : IsPrimitiveRoot (q^2) (4*n) := by
  rw [halfStep_sq,← odd_shift hn]
  exact v_primitive hn _

theorem odd_value : (q^2)^n = Complex.I := by
  rw [halfStep_sq,v,odd_shift,← Complex.exp_nat_mul]
  have f : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  convert Complex.exp_pi_div_two_mul_I using 2
  push_cast
  field_simp
  ring

theorem odd_norm : ‖q‖ = 1 :=
  Complex.norm_eq_one_of_pow_eq_one (halfStep_primitive hn _).pow_eq_one
    (by rw [odd_shift]; omega)

theorem odd_loop : (q - q⁻¹) * (((V).qdim : ℂ) - 1) = 2*Complex.I := by
  let x := π/(κ)
  have e : q = Complex.exp ((x:ℂ)*Complex.I) := by
    unfold halfStep x
    congr 1
    push_cast
    rw [← div_div]
    ring
  have h : (↑(2*n : ℕ) : ℝ)*π/κ = π/2 := by
    have f : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    rw [odd_shift]
    push_cast
    field_simp
    ring
  have nz : (sin x : ℂ) ≠ 0 := by exact_mod_cast (sin_pos (k:=K) hn).ne'
  rw [e,vector_qdim,h,sin_pi_div_two]
  change (Complex.exp ((x:ℂ)*Complex.I) - _) * (((1 / sin x + 1 : ℝ) : ℂ) - 1) = _
  push_cast
  rw [add_sub_cancel_right,← Complex.exp_neg,Complex.exp_mul_I,← neg_mul,Complex.exp_mul_I,
    Complex.cos_neg,Complex.sin_neg,← Complex.ofReal_sin]
  field_simp
  ring

theorem letter_square (i : Fin n) : pair hn (eps i) (eps i) = 1 := by
  have e := pair_eps hn (eps i) i
  rw [doubled_eps hn,ite_eq_left rfl] at e
  norm_num at e
  linarith

theorem box_casimir {x : ℕ × ℕ} (h : AddBox (A) (B') x) :
    b.val.casimir = a.val.casimir + 2*(content n x : ℝ) := by
  obtain ⟨i,hi,p⟩ := degree_of_box hn h
  let u := (T).dynkinCoordinates.symm (eps i)
  have he : b.val.shifted = a.val.shifted + u := by
    apply (T).dynkinCoordinates.injective
    rw [coordinates_add]
    have e : (T).dynkinCoordinates u = eps i := (T).dynkinCoordinates.apply_symm_apply _
    rw [e]
    ext j
    have hj := congrFun p j
    change (b.val.val j : ℤ) = (a.val.val j : ℤ) + eps i j at hj
    rw [Pi.add_apply, Weight.coordinates_shifted, Weight.coordinates_shifted, hj, add_right_comm]
  have hs : (T).levelForm.form u u = 1 := letter_square hn i
  have hp : 2 * (T).levelForm.form a.val.shifted u = (position hn a.val.val i : ℝ) := by
    rw [show a.val.shifted = (T).dynkinCoordinates.symm (fun j => (a.val.val j : ℤ)+1) by
      apply (T).dynkinCoordinates.injective
      rw [Equiv.apply_symm_apply]
      ext j
      rw [Weight.coordinates_shifted]]
    exact pair_eps hn _ i
  have e := b.val.shifted_norm
  rw [he,Submodule.coe_add,map_add,LinearMap.map_add₂,LinearMap.map_add₂,
    (T).levelForm.symmetric.eq u a.val.shifted,hs,a.val.shifted_norm] at e
  have f : position hn a.val.val i = 2*content n x - 1 := by
    have eq : position hn a.val.val i = doubled i a.val.degree + position hn 0 i := by
      rw [← show doubled i (a.val.degree + (fun j => ((0 : Fin n → ℕ) j : ℤ)+1)) =
        doubled i a.val.degree + position hn 0 i from map_add _ _ _]
      rfl
    rw [eq,diagram_rows hn a,hi,h.row.1,shift_zero,content]
    omega
  rw [f] at hp
  push_cast at hp
  linarith

theorem box_twist {x : ℕ × ℕ} (h : AddBox (A) (B') x) :
    b.val.twist = a.val.twist * (q^2)^content n x := by
  rw [halfStep_sq,Weight.twist,Weight.twist,box_casimir hn h,v,
    ← Complex.exp_int_mul,← Complex.exp_add,shiftedLevel]
  congr 1
  push_cast
  ring

theorem move_twist {u : ℤ} (h : Move n (A) (B') u) :
    b.val.twist = a.val.twist * (q^2)^u := by
  rcases h with ⟨x,p,rfl⟩|⟨x,p,rfl⟩|⟨e,_,rfl⟩
  · exact box_twist hn p
  · rw [box_twist hn p,zpow_neg,mul_assoc,mul_inv_cancel₀, mul_one]
    exact zpow_ne_zero _ ((odd_root hn).ne_zero (by omega))
  obtain rfl := (diagrams hn).injective (Subtype.ext e)
  simp

end CatLib.WZW.TypeB

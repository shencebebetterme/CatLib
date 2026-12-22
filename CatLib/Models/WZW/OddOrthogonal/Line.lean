/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 23:35:47 +08:00
-/
module

public import CatLib.Models.WZW.OddOrthogonal.Parameters
public import CatLib.Models.WZW.Fields.TypeBCoordinates
public import CatLib.FusionCategory.Fermionic.LineCentralizer
public import CatLib.FusionCategory.Braid.PositiveLink

/-! # The fermionic simple current in the odd orthogonal family -/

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
open CategoryTheory MonoidalCategory FusionCenter Fermionic
local notation "M" => quantumModel (T) (K)
local notation "WC" => W (T) (K)
local notation "l" => Model.labels (M)
local notation "P" => RibbonCategory.ribbon (C:=WC)
local notation "f" => l (F)

theorem odd_twist (x : L) : twistScalar ℂ (P) (l x) = x.twist := by
  let e := (M).repIso x
  apply smul_left_injective ℂ (id_nonzero (l x).rep)
  dsimp only
  rw [twistScalar_smul_id]
  apply (cancel_mono e.hom).mp
  have ht := (P).θ.hom.naturality e.hom
  simpa only [Functor.id_map, Functor.id_obj, (M).twist, Linear.smul_comp,
    Linear.comp_smul,Category.comp_id,Category.id_comp] using ht.symm

theorem line_casimir : (F).casimir = ((K : ℕ):ℝ) * ((κ):ℝ) := by
  have e : (R).vector = (T).dynkinCoordinates.symm (eps (i₀)) :=
    congrArg (T).dynkinCoordinates.symm (vector_degree hn (k:=1) le_rfl (i₀) rfl)
  have sq : (T).levelForm.form (R).vector (R).vector = 1 := by
    rw [e]; exact letter_square hn _
  have p : 2*(T).levelForm.form (T).weylVector (R).vector = (2*(n:ℝ)-1) := by
    rw [e]
    have r : doubled (i₀) (fun _ : Fin n => 1) = 2*(n:ℤ)-1 := by
      have h := shift_zero hn (i₀)
      simp only [position,Pi.zero_apply,Nat.cast_zero,zero_add] at h
      omega
    change 2 * pair hn (fun _ => 1) (eps (i₀)) = _
    rw [pair_eps,r]
    push_cast
    rfl
  have h := (F).shifted_norm
  rw [Corner.shifted,Submodule.coe_add,Submodule.coe_smul_of_tower,← Nat.cast_smul_eq_nsmul ℝ,map_add,LinearMap.map_add₂,
    LinearMap.map_add₂] at h
  simp only [map_smul,smul_eq_mul,LinearMap.smul_apply,sq] at h
  rw [(T).levelForm.symmetric.eq (R).vector.val (T).weylVector.val] at h
  rw [odd_shift]
  push_cast at h ⊢
  linear_combination -h + (2*(n:ℝ)+1)*p

theorem line_spin : twistScalar ℂ (P) (f) = -1 := by
  rw [odd_twist,Weight.twist,line_casimir,Complex.ofReal_mul,Complex.ofReal_natCast,
    Complex.ofReal_natCast,show ((K:ℕ):ℂ) + (T).dualCoxeter = ((κ):ℂ) from
      (Nat.cast_add _ _).symm,← mul_assoc,mul_div_cancel_right₀ _ (by
      exact_mod_cast ((T).shiftedLevel_pos (K)).ne'),mul_comm,Complex.exp_nat_mul,
      Complex.exp_pi_mul_I]
  exact (show Odd (K) from ⟨n,rfl⟩).neg_one_pow

theorem odd_line : LinePair (f) where
  different e := by
    have h := line_spin hn
    rw [e,twistScalar_vacuum_over] at h
    norm_num at h
  dual := by rw [← quantumModel_labels_charge,charge_eq]
  fp := (quantumModel_fpDim _).trans (Corner.qdim (vector_integral hn))

theorem neutral_line (x : L) : Centralizes (l x).rep (f).rep ↔ Even (x.val (U)) := by
  have e : (P).sMatrix ℂ (l x) (f) = (-1:ℂ)^x.val (U) * (x.qdim : ℂ) := by
    rw [quantumModel_character,Corner.character (vector_integral hn),
      Corner.qdim (vector_integral hn),Complex.ofReal_one,mul_one]
    exact congrArg (· * (x.qdim : ℂ)) (phase_vector hn x)
  have z := (odd_line hn).fp
  have p := quantumModel_positive (T) (K)
  constructor
  · intro h
    have t := (P).sMatrix_of_centralizes ℂ _ _ h
    change _ = ribbonSimpleDimension (P) (l x) * ribbonSimpleDimension (P) (f) at t
    rw [p _,p _,quantumModel_fpDim,z,Complex.ofReal_one,mul_one,e] at t
    rcases Nat.even_or_odd (x.val (U)) with a|a
    · exact a
    rw [a.neg_one_pow] at t
    exact False.elim (Complex.ofReal_ne_zero.mpr x.qdim_pos.ne' (by linear_combination -t/2))
  intro h
  apply p.centralizes_of_link
  dsimp only
  rw [e,h.neg_one_pow,one_mul,quantumModel_fpDim,z,Complex.ofReal_one,mul_one]

theorem neutral_self : Centralizes (f).rep (f).rep := by
  rw [neutral_line]
  simp [Corner.along,vector,spinNode,Fin.ext_iff,show n-1 ≠ 0 by omega]

end CatLib.WZW.TypeB

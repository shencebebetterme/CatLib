/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:08:02 +08:00
-/
module

public import CatLib.HopfAlgebra.Super.Translation

/-! # How the two translations move through coproducts and antipodes -/

@[expose] public section
noncomputable section
namespace CatLib.ParityCharacter
open Coalgebra HopfAlgebra WithConv Module TensorProduct FiniteDual HopfLifting
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] (z : ParityCharacter k H)
local notation "D" => WithConv (Dual k H)
local notation "Z" => toConv z.point.toLinearMap
local notation "Δ" => comul (R := k) (A := H)
local notation "S" => antipode k (A := H)
local notation "L" => z.left.toLinearMap
local notation "R" => z.right.toLinearMap
local notation "T" => z.parity.toLinearMap

theorem comul_left (x : H) : (Δ) (z.left x) = (L).rTensor H ((Δ) x) := by
  apply pair_ext (k := k)
  intro f g
  have e (v : H ⊗[k] H) : pair f.ofConv g.ofConv ((L).rTensor H v) =
      pair ((Z) * f).ofConv g.ofConv v := by
    induction v using TensorProduct.inductionOn with
    | add a b i j => simp only [map_add,i,j]
    | tmul a b => rw [LinearMap.rTensor_tmul,pair_tmul,pair_tmul,AlgHom.toLinearMap_apply,dual_left]
  rw [e, QuantumDouble.pair_comul, QuantumDouble.pair_comul, dual_left, mul_assoc]

theorem comul_right (x : H) : (Δ) (z.right x) = (R).lTensor H ((Δ) x) := by
  apply pair_ext (k := k)
  intro f g
  have e (v : H ⊗[k] H) : pair f.ofConv g.ofConv ((R).lTensor H v) =
      pair f.ofConv (g * (Z)).ofConv v := by
    induction v using TensorProduct.inductionOn with
    | add a b i j => simp only [map_add,i,j]
    | tmul a b => rw [LinearMap.lTensor_tmul,pair_tmul,pair_tmul,AlgHom.toLinearMap_apply,dual_right]
  rw [e, QuantumDouble.pair_comul, QuantumDouble.pair_comul, dual_right, mul_assoc]

theorem middle (x : H) : TensorProduct.map (R) (L) ((Δ) x) = (Δ) x := by
  apply pair_ext (k := k)
  intro f g
  have e (v : H ⊗[k] H) : pair f.ofConv g.ofConv (TensorProduct.map (R) (L) v) =
      pair (f * (Z)).ofConv ((Z) * g).ofConv v := by
    induction v using TensorProduct.inductionOn with
    | add a b i j => simp only [map_add,i,j]
    | tmul a b =>
      rw [TensorProduct.map_tmul,pair_tmul,pair_tmul,AlgHom.toLinearMap_apply,
        AlgHom.toLinearMap_apply,dual_right,dual_left]
  rw [e, QuantumDouble.pair_comul, QuantumDouble.pair_comul, mul_assoc, ← mul_assoc (Z),
    z.square,one_mul]

theorem comul_parity (x : H) :
    (Δ) (z.parity x) = TensorProduct.map (T) (T) ((Δ) x) := by
  rw [parity_apply,comul_left,comul_right]
  have e (v : H ⊗[k] H) : (L).rTensor H ((R).lTensor H (TensorProduct.map (R) (L) v)) =
      TensorProduct.map (T) (T) v := by
    induction v using TensorProduct.inductionOn with
    | add a b i j => simp only [map_add,i,j]
    | tmul a b => simp only [TensorProduct.map_tmul, LinearMap.lTensor_tmul,LinearMap.rTensor_tmul,
        AlgHom.toLinearMap_apply,parity_apply,commute]
  rw [← e, middle]

theorem antipode_left (x : H) : (S) (z.left x) = z.right ((S) x) := by
  have e := LinearMap.congr_fun (comul_antipode_reverse (k := k) (H := H)) x
  change (S) (onLeft z.point ((Δ) x)) = onRight z.point ((Δ) ((S) x))
  rw [LinearMap.comp_apply,LinearMap.comp_apply,LinearMap.comp_apply] at e
  rw [e]
  generalize (Δ) x = v
  induction v using TensorProduct.inductionOn with
  | add a b i j => simp only [map_add,i,j]
  | tmul a b => simp [point_antipode]

theorem antipode_right (x : H) : (S) (z.right x) = z.left ((S) x) := by
  have e := LinearMap.congr_fun (comul_antipode_reverse (k := k) (H := H)) x
  change (S) (onRight z.point ((Δ) x)) = onLeft z.point ((Δ) ((S) x))
  rw [LinearMap.comp_apply,LinearMap.comp_apply,LinearMap.comp_apply] at e
  rw [e]
  generalize (Δ) x = v
  induction v using TensorProduct.inductionOn with
  | add a b i j => simp only [map_add,i,j]
  | tmul a b => simp [point_antipode]

theorem antipode_parity (x : H) : (S) (z.parity x) = z.parity ((S) x) := by
  rw [parity_apply, antipode_left, antipode_right, commute, parity_apply]

end CatLib.ParityCharacter

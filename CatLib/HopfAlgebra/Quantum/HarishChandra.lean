/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 05:13:00 +08:00
-/
module

public import CatLib.HopfAlgebra.BalancedFirst
public import CatLib.HopfAlgebra.Quantum.PairedQuotient
public import CatLib.HopfAlgebra.Quantum.ToralCharacter
public import CatLib.HopfAlgebra.Quantum.LowestCoefficient

/-! # Torus projection and matrix coefficients on the balanced double -/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Borel
open Coalgebra WithConv SkewGeneration TriangularDecomposition CoradicalGenerators
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H] {ι : Type*}
    {D : Datum k ι} {π : U D →ₐc[k] H}
local notation "Γ" => GroupLike k H

local notation "T" => MonoidAlgebra k (Γ)

namespace Side
variable {B : Type*} [Ring B] [HopfAlgebra k B] {sign : Bool} (s : Side π sign B)

def evaluation (χ : (Γ) →* kˣ) : B →ₐ[k] k :=
  (MonoidAlgebra.lift k k (Γ) ((Units.coeHom k).comp χ)).comp s.split.r.toAlgHom

theorem evaluation_torus (χ : (Γ) →* kˣ) (g : Γ) :
    s.evaluation χ (s.torus g) = χ g := by
  change MonoidAlgebra.lift k k (Γ) _ (s.split.r (s.split.s (MonoidAlgebra.of k (Γ) g))) = _
  rw [s.split.retract,MonoidAlgebra.lift_of]
  rfl

theorem evaluation_root (χ : (Γ) →* kˣ) (i : ι) (hw : D.w i i ≠ 1) :
    s.evaluation χ (s.root i) = 0 := by
  let c := if sign then D.w i i else (D.w i i)⁻¹
  have ne : c ≠ 1 := by unfold c; split <;> simp [hw]
  have e := congrArg (s.evaluation χ) (s.normalize_toral i i)
  rw [map_mul,map_smul,map_mul,evaluation_torus,mul_comm] at e
  by_contra nz
  exact ne (smul_left_injective k (mul_ne_zero nz (Units.ne_zero (χ (QuantumGroup.toral π i))))
    (e.symm.trans (one_smul k _).symm))

end Side

variable {P N : Type*} [Ring P] [HopfAlgebra k P] [Ring N] [HopfAlgebra k N]
    (pos : Side π true P) (neg : Side π false N)
    (bal : Balanced pos.split neg.split pos.incl neg.incl)
include bal

/-- Project to the torus along the two nilpotent halves, then evaluate
an arbitrary torus character. -/
theorem torus_coefficient (χ : (Γ) →* kˣ) (hw : ∀ i, D.w i i ≠ 1) :
    ∃ f : H →ₗ[k] k, f 1 = 1 ∧ (∀ i y, f (π (E D i) * y) = 0) ∧
      (∀ i y, f (y * π (F D i)) = 0) ∧
      ∀ i y, f (y * π (K D i)) = f y * χ (toral π i) := by
  obtain ⟨p,hp⟩ := bal.lift pos.split.r neg.split.r fun t =>
    (pos.split.retract t).trans (neg.split.retract t).symm
  let g := MonoidAlgebra.lift k k (Γ) ((Units.coeHom k).comp χ)
  let f := g.toLinearMap.comp p.toLinearMap
  have eval (x : P) (y : N) :
      f (pos.incl x * neg.incl y) = pos.evaluation χ x * neg.evaluation χ y := by
    change g (p _) = _
    rw [hp,map_mul]
    rfl
  refine ⟨f,by simpa using eval 1 1,?_,?_,?_⟩
  · intro i y
    obtain ⟨w,rfl⟩ := bal.onto y
    induction w using TensorProduct.inductionOn with
    | add _ _ a b => rw [map_add,mul_add,map_add,a,b,add_zero]
    | tmul x y =>
      change f (π (E D i) * (pos.incl x * neg.incl y)) = 0
      rw [← mul_assoc,← show pos.incl (pos.root i) = π (E D i) from pos.simple i,
        ← map_mul,eval,map_mul,pos.evaluation_root χ i (hw i),zero_mul,zero_mul]
  · intro i y
    obtain ⟨w,rfl⟩ := bal.onto y
    induction w using TensorProduct.inductionOn with
    | add _ _ a b => rw [map_add,add_mul,map_add,a,b,add_zero]
    | tmul x y =>
      change f (pos.incl x * neg.incl y * π (F D i)) = 0
      rw [mul_assoc,← show neg.incl (neg.root i) = π (F D i) from neg.simple i,
        ← map_mul,eval,map_mul,neg.evaluation_root χ i (hw i),mul_zero,mul_zero]
  intro i y
  obtain ⟨w,rfl⟩ := bal.onto y
  induction w using TensorProduct.inductionOn with
  | add _ _ a b => rw [map_add,add_mul,map_add,a,b,map_add,add_mul]
  | tmul x y =>
    change f (pos.incl x * neg.incl y * (toral π i).val) =
      f (pos.incl x * neg.incl y) * _
    rw [mul_assoc,← neg.torus_val,← map_mul,eval,map_mul,neg.evaluation_torus,eval,mul_assoc]

theorem coefficient_descends (χ : (Γ) →* kˣ) (hw : ∀ i, D.w i i ≠ 1)
    (f : U D →ₗ[k] k) (raise : ∀ i x, f (E D i * x) = 0)
    (lower : ∀ i x, f (x * F D i) = 0)
    (weight : ∀ i x, f (x * K D i) = f x * χ (toral π i)) :
    ∃ g : H →ₗ[k] k, ∀ x, g (π x) = f x := by
  obtain ⟨p,one,up,dn,wt⟩ := torus_coefficient pos neg bal χ hw
  let q := f 1 • p
  have e : f = q.comp π.toLinearMap := by
    apply lowest_coefficient_ext (fun i => χ (toral π i)) _ raise _ lower _ weight
    · intro i x
      change f 1 • p (π (x * K D i)) = _
      rw [map_mul,wt,smul_eq_mul,← mul_assoc]
      rfl
    · change f 1 = f 1 • p (π 1)
      rw [map_one π,one,smul_eq_mul,mul_one]
    · intro i y
      change f 1 • p (π (E D i * y)) = 0
      rw [map_mul,up,smul_zero]
    · intro i y
      change f 1 • p (π (y * F D i)) = 0
      rw [map_mul,dn,smul_zero]
  exact ⟨q,fun x => (LinearMap.congr_fun e x).symm⟩

end CatLib.QuantumGroup.Borel

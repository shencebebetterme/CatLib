/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:47:30 +08:00
-/
module

public import CatLib.HopfAlgebra.Transport
public import Mathlib.RingTheory.HopfAlgebra.TensorProduct
public import Mathlib.RingTheory.TensorProduct.IsBaseChangeHom
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-! # Lifting an antipode across a local map

Etingof–Gelaki, Theorem 2.1(i), last step in existence. On a finite
free bialgebra, right convolution by the identity has invertible
determinant if this is true after a local scalar extension. Its inverse
then gives the unique antipode. The argument also works for nonreduced
base rings, as in lifting through successive powers of a maximal ideal.
-/

@[expose] public section
noncomputable section
namespace CatLib.AntipodeLifting
open HopfAlgebra Module WithConv Coalgebra
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

section
variable (R A : Type*) [CommRing R] [Ring A] [Bialgebra R A]

/-- The operator T sending f to the convolution product f * id. -/
def convolution : Module.End R (Module.End R A) where
  toFun f := (toConv f * toConv LinearMap.id).ofConv
  map_add' f g := by simp only [toConv_add, add_mul, ofConv_add]
  map_smul' r f := by simp only [toConv_smul, smul_mul_assoc, ofConv_smul, RingHom.id_apply]

/-- Given bijectivity of T, solve the left antipode equation. Injectivity
of T then gives the right antipode equation. -/
@[instance_reducible] def of_bijective (h : Function.Bijective (convolution R A)) : HopfAlgebra R A := by
  let u : WithConv (Module.End R A) := 1
  let S := (h.2 u.ofConv).choose
  have left : toConv S * toConv LinearMap.id = 1 :=
    congrArg toConv (h.2 u.ofConv).choose_spec
  refine HopfAlgebra.ofConvInverse S left ?_
  apply ofConv_injective
  apply h.1
  change ((toConv LinearMap.id * toConv S) * toConv LinearMap.id).ofConv =
    ((1 : WithConv (Module.End R A)) * toConv LinearMap.id).ofConv
  rw [mul_assoc, left, mul_one, one_mul]

end

section
variable (R A : Type*) [CommRing R] [Ring A] [HopfAlgebra R A]

theorem bijective_of_hopf : Function.Bijective (convolution R A) := by
  let f (g : Module.End R A) := (toConv g * toConv (antipode R)).ofConv
  have l : Function.LeftInverse f (convolution R A) := by
    intro g
    change ((toConv g * toConv LinearMap.id) * toConv (antipode R)).ofConv = g
    rw [mul_assoc, LinearMap.id_mul_antipode, mul_one]
  have r : Function.RightInverse f (convolution R A) := by
    intro g
    change ((toConv g * toConv (antipode R)) * toConv LinearMap.id).ofConv = g
    rw [mul_assoc, LinearMap.antipode_mul_id, mul_one]
  exact ⟨l.injective,r.surjective⟩

end

section
variable (R A K : Type*) [CommRing R] [Ring A] [Bialgebra R A] [CommRing K] [Algebra R K]
local notation "B" => K ⊗[R] A
local notation "ι" => TensorProduct.mk R K A 1

theorem inclusion : IsBaseChange K (ι) :=
  IsBaseChange.of_equiv (.refl K _) (fun _ => rfl)

private theorem convolution_tmul (f : Module.End R A) (a : A) :
    convolution K (B) ((inclusion R A K).endHom f) ((ι) a) = (ι) (convolution R A f a) := by
  let j := inclusion R A K
  change (toConv (j.endHom f) * toConv LinearMap.id : WithConv (Module.End K (B))) ((1 : K) ⊗ₜ[R] a) =
    (1 : K) ⊗ₜ[R] (toConv f * toConv LinearMap.id : WithConv (Module.End R A)) a
  rw [LinearMap.convMul_apply, LinearMap.convMul_apply, TensorProduct.comul_tmul,
    Bialgebra.comul_one, Algebra.TensorProduct.one_def]
  generalize comul (R := R) a = t
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
  | tmul x y =>
    simp only [TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_tmul, TensorProduct.map_tmul,
      LinearMap.mul'_apply, LinearMap.id_apply]
    rw [show j.endHom f ((1 : K) ⊗ₜ[R] x) = (1 : K) ⊗ₜ[R] f x from j.endHom_comp_apply f x,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul]

variable [Module.Finite R A] [Module.Free R A]

/-- Right convolution by the identity commutes with scalar extension. -/
theorem convolution_baseChange :
    (inclusion R A K).end.endHom (convolution R A) = convolution K (B) := by
  let j := inclusion R A K
  apply LinearMap.ext
  intro g
  induction g using j.end.inductionOn with
  | add x y hx hy => simp [hx,hy]
  | smul _ _ h => simp [h]
  | tmul f =>
    rw [IsBaseChange.endHom_comp_apply]
    apply LinearMap.ext
    intro x
    induction x using j.inductionOn with
    | add x y hx hy => simp [hx,hy]
    | smul _ _ h => simp [h]
    | tmul a =>
      rw [IsBaseChange.endHom_comp_apply]
      exact (convolution_tmul R A K f a).symm

/-- For a local scalar map, a finite free bialgebra admits an antipode
if its scalar extension is isomorphic to a Hopf algebra. -/
@[instance_reducible] def of_special_fiber [IsLocalHom (algebraMap R K)] {H : Type*} [Ring H] [HopfAlgebra K H]
    (e : (B) ≃ₐc[K] H) : HopfAlgebra R A := by
  let := transportHopfAlgebra e
  apply of_bijective
  rw [← Module.End.isUnit_iff, LinearMap.isUnit_iff_isUnit_det]
  apply isUnit_of_map_unit (algebraMap R K)
  rw [← IsBaseChange.det_endHom K _ (inclusion R A K).end, convolution_baseChange]
  exact LinearEquiv.isUnit_det' (LinearEquiv.ofBijective _ (bijective_of_hopf K (B)))

end
end CatLib.AntipodeLifting

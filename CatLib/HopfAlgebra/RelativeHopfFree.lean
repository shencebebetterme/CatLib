/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 11:23:27 +08:00
-/
module

public import CatLib.HopfAlgebra.RelativeHopfModule
public import CatLib.HopfAlgebra.FiniteModuleRep.FreeCopies
public import CatLib.HopfAlgebra.QuasiRep.NicholsZoellerField

/-! # Nichols–Zoeller freeness for relative Hopf modules -/

@[expose] public section
noncomputable section
namespace CatLib.RelativeHopfModule
open Coalgebra TensorProduct Module
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {k B H M : Type*} [Field k] [Ring B] [Ring H] [HopfAlgebra k B] [HopfAlgebra k H]
  [AddCommGroup M] [Module k M] [Module B M] [IsScalarTower k B M]
  (f : B →ₐc[k] H) (δ : LeftCoaction k H M)

def coordinates (k H M : Type*) [Field k] [AddCommGroup H] [Module k H] [FiniteDimensional k H]
    [AddCommGroup M] [Module k M] :
    H ⊗[k] M ≃ₗ[k] (Fin (finrank k H) → M) :=
  ((TensorProduct.comm k H M).trans
    (TensorProduct.congr (LinearEquiv.refl k M) (finBasis k H).equivFun)).trans
    (TensorProduct.piScalarRight k k M _)

theorem coordinates_tmul {k H M : Type*} [Field k] [AddCommGroup H] [Module k H]
    [AddCommGroup M] [Module k M] [FiniteDimensional k H] (x : H) (y : M) (i : Fin (finrank k H)) :
    coordinates k H M (x ⊗ₜ[k] y) i = (finBasis k H).equivFun x i • y := by
  simp [coordinates,TensorProduct.piScalarRight]

variable {n : ℕ} (p : H ≃ₗ[k] (Fin n → B)) (hp : ∀ b x i, p (f b * x) i = b * p x i)

def distribute (M : Type*) [AddCommGroup M] [Module k M] :
    H ⊗[k] M ≃ₗ[k] (Fin n → B ⊗[k] M) :=
  (TensorProduct.congr p (LinearEquiv.refl k M)).trans
    (TensorProduct.piLeft k M (fun _ : Fin n => B))

omit [Module B M] [IsScalarTower k B M] in
theorem distribute_tmul (x : H) (y : M) (i : Fin n) :
    distribute p M (x ⊗ₜ[k] y) i = p x i ⊗ₜ[k] y := by
  simp [distribute]

include hp in
theorem distribute_action (t : B ⊗[k] B) (x : H ⊗[k] M) (i : Fin n) :
    distribute p M (action f t x) i =
      action (BialgHom.id k B) t (distribute p M x i) := by
  induction x with
  | add x y hx hy => simp only [map_add,Pi.add_apply,hx,hy]
  | tmul x y =>
    induction t with
    | add s t hs ht => simp only [map_add, LinearMap.add_apply, Pi.add_apply, hs, ht]
    | tmul a b =>
      rw [action_tmul, distribute_tmul, distribute_tmul, action_tmul, hp]
      rfl


variable [FiniteDimensional k M]

/-- Coordinates for the tensor product of the regular module with M. -/
def regularCoordinates (k B M : Type*) [Field k] [Ring B] [HopfAlgebra k B]
    [AddCommGroup M] [Module k M] [Module B M] [IsScalarTower k B M]
    [FiniteDimensional k M] :
    B ⊗[k] M ≃ₗ[k] (Fin (finrank k M) → B) :=
  ((regularShift k B M).symm.trans (TensorProduct.comm k B M)).trans (coordinates k M B)

theorem regularCoordinates_action (b : B) (x : B ⊗[k] M) :
    regularCoordinates k B M (action (BialgHom.id k B) (comul (R := k) b) x) =
      b • regularCoordinates k B M x := by
  obtain ⟨z,rfl⟩ := (regularShift k B M).surjective x
  induction z with
  | add s t hs ht => rw [map_add,map_add,map_add,map_add,hs,ht,smul_add]
  | tmul a y =>
    rw [← regularShift_action]
    ext i
    simp only [regularCoordinates,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,
      comm_tmul,coordinates_tmul,Pi.smul_apply,smul_eq_mul,mul_smul_comm]

variable [FiniteDimensional k H]

include hp in
/-- On each of the n regular summands in H, use the inverse regular shear.
This gives free coordinates for a positive number of copies of M. -/
theorem power_equiv (h : Compatible f δ) :
    Nonempty ((Fin (finrank k H) → M) ≃ₗ[B] (Fin n → Fin (finrank k M) → B)) := by
  let e := ((coordinates k H M).symm.trans (shift δ)).trans
    ((distribute p M).trans (LinearEquiv.piCongrRight fun _ => regularCoordinates k B M))
  refine ⟨{ e.toAddEquiv with map_smul' := ?_ }⟩
  intro b x
  change e (b • x) = b • e x
  obtain ⟨z,rfl⟩ := (coordinates k H M).surjective x
  induction z with
  | add s t hs ht => rw [map_add,smul_add,map_add,map_add,hs,ht,smul_add]
  | tmul a y =>
    have hb : b • coordinates k H M (a ⊗ₜ[k] y) = coordinates k H M (a ⊗ₜ[k] (b • y)) := by
      ext i
      rw [Pi.smul_apply,coordinates_tmul,coordinates_tmul,smul_comm]
    rw [hb]
    funext i
    simp only [e,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,
      LinearEquiv.piCongrRight_apply,Pi.smul_apply,shift_action f δ h,
      distribute_action f p hp,regularCoordinates_action]


/-- Every finite-dimensional relative left Hopf module is free over the
Hopf subalgebra, over any field. -/
theorem free_finite (hf : Function.Injective f) (h : Compatible f δ) : Module.Free B M := by
  let : Nontrivial H := Bialgebra.nontrivial k
  let := Module.compHom H f.toAlgHom.toRingHom
  let : IsScalarTower k B H := ⟨fun r a x => by
    change f (r • a) * x = r • (f a * x)
    rw [map_smul,smul_mul_assoc]⟩
  let : FiniteDimensional k B := FiniteDimensional.of_injective f.toLinearMap hf
  obtain ⟨n,_,_,⟨u⟩⟩ := exists_basis_of_injective_bialgHom k f hf
  have hu (b : B) (x : H) (i : Fin n) : u (f b * x) i = b * u x i :=
    congrFun (u.map_smul b x) i
  obtain ⟨e⟩ := power_equiv f δ (u.restrictScalars k) hu h
  let c := LinearEquiv.piCurry B (fun (_ : Fin n) (_ : Fin (finrank k M)) => B)
  exact FiniteModuleRep.free_of_copies (Bialgebra.counitAlgHom k B)
    finrank_pos (e.trans c.symm)

end CatLib.RelativeHopfModule

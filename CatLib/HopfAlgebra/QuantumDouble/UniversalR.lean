/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 01:24:22 +08:00
-/
module

public import CatLib.HopfAlgebra.QuantumDouble.UniversalRAction
public import CatLib.HopfAlgebra.QuantumDouble.UniversalRHexagon
public import CatLib.HopfAlgebra.QuantumDouble.Presented

/-! # The universal R-matrix of the quantum double

The center construction and the free-product presentation have the same
canonical R-matrix under the Hopf equivalence of EGNO §7.14.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumDouble

open WithConv Coalgebra
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false

universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
attribute [local instance] dualCopHopfAlgebra
local notation "B" => reconstructed k H
local notation "P" => Presented k H

/-- The canonical quasitriangular structure on the double (EGNO 8.3.8). -/
def quasitriangular : QuasitriangularStructure k (B) where
  antipode_bijective := finite_antipode_bijective k (B)
  R := universalR k H
  delta_first := canonicalImage_deltaFirst k H (ofBialgebra k H) (ofDualBialgebra k H)
  delta_last := canonicalImage_deltaLast k H (ofBialgebra k H) (ofDualBialgebra k H)
  intertwines a := by rw [universalR_commutes_comul, mul_assoc, Units.mul_inv, mul_one]

/-- The sum of ordinary and dual basis vectors gives the same tensor for every basis. -/
theorem universalR_eq_sum {ι : Type*} [Fintype ι] (b : Module.Basis ι k H) :
    (universalR k H).val = ∑ n, ofAlgebra k H (b n) ⊗ₜ[k] ofDual k H (toConv (b.coord n)) :=
  canonicalImage_eq_sum k H b _ _

/-- The R-matrix in the quotient presentation by generators and relations. -/
def presentedR : (P ⊗[k] P)ˣ :=
  canonicalImage k H (OrderedPresentation.left (cross k H)) (OrderedPresentation.right (cross k H))

theorem presentedR_eq_sum {ι : Type*} [Fintype ι] (b : Module.Basis ι k H) :
    (presentedR k H).val = ∑ n, OrderedPresentation.left (cross k H) (b n) ⊗ₜ[k]
      OrderedPresentation.right (cross k H) (toConv (b.coord n)) :=
  canonicalImage_eq_sum k H b _ _

/-- The isomorphism of the two doubles preserves the canonical element. -/
theorem map_presentedR :
    Algebra.TensorProduct.map (presentationEquiv k H).toAlgHom (presentationEquiv k H).toAlgHom
      (presentedR k H).val = (universalR k H).val := by
  let b := Module.finBasis k H
  rw [presentedR_eq_sum k H b, universalR_eq_sum k H b, map_sum]
  simp only [Algebra.TensorProduct.map_tmul, AlgEquiv.coe_toAlgHom,
    presentationEquiv_left, presentationEquiv_right]

/-- The canonical quasitriangular structure on the quotient by the double cross relation. -/
def presentedQuasitriangular : QuasitriangularStructure k (P) := by
  let e := doubleEquiv k H
  let I := e.symm.toBialgHom.comp (ofBialgebra k H)
  let J := e.symm.toBialgHom.comp (ofDualBialgebra k H)
  have eq : canonicalImage k H I.toAlgHom J.toAlgHom = presentedR k H := by
    apply Units.ext
    let b := Module.finBasis k H
    rw [canonicalImage_eq_sum k H b, presentedR_eq_sum k H b]
    apply Finset.sum_congr rfl
    intro n _
    congr 1
    · apply (presentationEquiv k H).injective
      exact ((presentationEquiv k H).apply_symm_apply _).trans (presentationEquiv_left k H _).symm
    · apply (presentationEquiv k H).injective
      exact ((presentationEquiv k H).apply_symm_apply _).trans (presentationEquiv_right k H _).symm
  refine ⟨finite_antipode_bijective k (P), presentedR k H, eq ▸ canonicalImage_deltaFirst k H I J,
    eq ▸ canonicalImage_deltaLast k H I J, fun a => ?_⟩
  let E := Algebra.TensorProduct.congr (presentationEquiv k H) (presentationEquiv k H)
  have m (t : P ⊗[k] P) : E t =
      Algebra.TensorProduct.map (presentationEquiv k H).toAlgHom (presentationEquiv k H).toAlgHom t := rfl
  have Δ : E (comul (R := k) a) = comul (R := k) (e a) :=
    CoalgHomClass.map_comp_comul_apply e a
  have swap (t : P ⊗[k] P) : E (Algebra.TensorProduct.comm k P P t) =
      Algebra.TensorProduct.comm k (B) (B) (E t) := by
    induction t with
    | tmul a b => rfl
    | add p q hp hq => simp only [map_add, hp, hq]
  apply E.injective
  have re := (m (presentedR k H).val).trans (map_presentedR k H)
  have ri : E ((presentedR k H)⁻¹).val = ((universalR k H)⁻¹).val :=
    congrArg (fun w : (B ⊗[k] B)ˣ => w.inv)
      (show Units.map E.toAlgHom.toMonoidHom (presentedR k H) = universalR k H from Units.ext re)
  rw [swap, map_mul, map_mul, Δ, re, ri]
  exact (quasitriangular k H).intertwines (e a)

end CatLib.QuantumDouble

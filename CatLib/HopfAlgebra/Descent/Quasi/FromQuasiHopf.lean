/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 01:42:26 +08:00
-/
module

public import CatLib.HopfAlgebra.Descent.Quasi.Equations

/-! # Recording a semisimple quasi-Hopf structure in the coefficient equations -/

@[expose] public section
noncomputable section
namespace CatLib.ScalarDescent.Quasi
open Module Function
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {k H : Type*} [Field k] [Ring H] [Algebra k H]
open QuasiBialgebra

theorem exists_data [IsSemisimpleRing H] (Q : QuasiBialgebra k H)
    (h : Q.IsQuasiHopf) : ∃ d : Data k H, d.Laws := by
  obtain ⟨s,p⟩ := h
  let S := unopAntipode s.S
  have b : Bijective S := (MulOpposite.opLinearEquiv k).symm.bijective.comp p
  let e := LinearEquiv.ofBijective S b
  obtain ⟨t,w,u⟩ := exists_normalized_leftIntegral_of_isSemisimpleRing Q.counit
  let d : Data k H := ⟨Q.delta.toLinearMap,Q.counit.toLinearMap,
    Q.associator.val,(Q.associator⁻¹).val,S,e.symm.toLinearMap,s.α,s.β,t⟩
  refine ⟨d,⟨map_one Q.delta,map_mul Q.delta,map_one Q.counit,map_mul Q.counit,
    Q.associator.val_inv,Q.associator.inv_val,Q.quasi_coassoc,Q.pentagon,
    Q.counit_left,Q.counit_right,Q.normalized,?_,?_,fun x => e.symm_apply_apply x,
    fun x => e.apply_symm_apply x,s.eval_identity,s.coeval_identity,s.triangle,
    s.triangle_inv,w,u⟩⟩
  · exact congrArg MulOpposite.unop (map_one s.S)
  exact fun x y => congrArg MulOpposite.unop (map_mul s.S x y)

end CatLib.ScalarDescent.Quasi

/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 09:56:45 +08:00
-/
import papers.P1997_Davydov_TwistingMonoidalStructures.Main

/-! # The kernel of forgetting associativity compatibility -/

noncomputable section
open CatLib CatLib.DavydovYetter
open CategoryTheory Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

open Twisting
variable {C : Type*} [Category* C] (A : TensorReassociation C) [A.Coherent]

example (p q : A.Comparison A (𝟭 C)) :
    second (q.comp p) = second p * second q := second_comp p q

example (p : A.Comparison A (𝟭 C)) :
    (TensorAut.kernelEquiv A (second p)).val = TensorAut.fixed p := TensorAut.kernelEquiv_second p

example (k : Type*) [CommRing k] [Preadditive C] [Linear k C] :
    hTwo (identity A) ≃* ((TensorAut.forget A).subgroupComap (linearAut k A)).ker :=
  linearKernelEquiv k A

#print axioms Twisting.odd_commute
#print axioms Twisting.even_commute
#print axioms Twisting.outside_central
#print axioms Twisting.merge_central
#print axioms Twisting.mem_twoCycles
#print axioms Twisting.classOf_eq
#print axioms Twisting.classOf_mul
#print axioms Twisting.second_eq
#print axioms Twisting.second_comp
#print axioms Twisting.second_identity
#print axioms Twisting.ProductAut.of_mul
#print axioms Twisting.Strong.counit
#print axioms Twisting.TensorAut.forget
#print axioms Twisting.TensorAut.mem_ker
#print axioms Twisting.TensorAut.kernelEquiv
#print axioms Twisting.TensorAut.kernelEquiv_second
#print axioms Twisting.mem_linearAut
#print axioms Twisting.mem_linearTensorAut
#print axioms Twisting.linearKernelEquiv

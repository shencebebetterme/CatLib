/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 17:01:27 +08:00
-/
import CatLib.HopfAlgebra.SkewPrimitiveBaer

noncomputable section

open CatLib GrouplikeExtension TensorProduct

variable {k : Type*} [Field k] {A : Type*} [AddCommGroup A] [Module k A] [Coalgebra k A]
  (g h : GroupLike k A)

example (E : GrouplikeExtension g h) (v : E.V) (hv : E.p v = 1) :
    ∃ x : Coalgebra.skewPrimitive k g.val h.val,
      E.ρ.coact v = E.i 1 ⊗ₜ[k] x.val + v ⊗ₜ[k] h.val :=
  ⟨⟨E.coefficient v hv, E.isSkewPrimitive_coefficient v hv⟩, E.coact_lift v hv⟩

example : Quotient (extensionSetoid g h) ≃
    ((Coalgebra.skewPrimitive k g.val h.val) ⧸ trivialLine g h) :=
  extensionClassEquiv g h

example : ((Coalgebra.skewPrimitive k g.val h.val) ⧸ trivialLine g h) ≃ₗ[k] YonedaExt₁ h g :=
  skewPrimitiveEquiv g h

example (E F G : GrouplikeExtension g h) :
    G.yonedaClass = E.yonedaClass + F.yonedaClass ↔ Nonempty (BaerDiagram E F G) :=
  E.yonedaClass_add_iff F G

example (E G : GrouplikeExtension g h) (r : k) :
    G.yonedaClass = r • E.yonedaClass ↔ Nonempty (ScalarDiagram E G r) :=
  E.yonedaClass_smul_iff G r

#check GrouplikeExtension.coefficient_change
#check GrouplikeExtension.ofSkewPrimitive
#check GrouplikeExtension.equivalent_iff_classOf_eq
#check GrouplikeExtension.extensionClassEquiv
#print axioms GrouplikeExtension.coefficient_change
#print axioms GrouplikeExtension.extensionClassEquiv
#print axioms GrouplikeExtension.skewPrimitiveEquiv
#print axioms GrouplikeExtension.BaerDiagram.surjective
#print axioms GrouplikeExtension.BaerDiagram.kernel_iff
#print axioms GrouplikeExtension.yonedaClass_add_iff
#print axioms GrouplikeExtension.yonedaClass_smul_iff
#print axioms GrouplikeExtension.yonedaClass_eq_zero_iff

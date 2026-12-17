/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:00:05 +08:00
-/
import CatLib.HopfAlgebra.ComoduleTensor.InverseDual
import CatLib.HopfAlgebra.ComoduleTensor.BidualCoevaluation

/-! EGNO 5.3.8. The coaction formula and the bidual isomorphism. -/

noncomputable section
open CategoryTheory CatLib
open scoped TensorProduct ModuleCat

section Raw
variable {k H V : Type*} [Field k] [AddCommGroup H] [Module k H] [Coalgebra k H]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : RightCoaction k H V) (s : H →ₗ[k] H)
    (hs : ∀ a, Coalgebra.comul (R := k) (s a) =
      TensorProduct.map s s (TensorProduct.comm k H H (Coalgebra.comul (R := k) a)))
    (hc : ∀ a, Coalgebra.counit (R := k) (s a) = Coalgebra.counit (R := k) a)

example (φ : Module.Dual k V) (x : V) :
    TensorProduct.lid k H ((Module.Dual.eval k V x).rTensor H ((ρ.dualOf s hs hc).coact φ)) =
      s (TensorProduct.lid k H (φ.rTensor H (ρ.coact x))) :=
  ρ.dualOf_eval s hs hc φ x

end Raw

universe u
variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H]
    (h : HasBijectiveAntipode k H) (X : FiniteRightComodule k H)

open CatLib.FiniteRightComodule

example : X ≅ dual (inverseDual h X) := bidualIso h X
example (x : X.obj) (φ : (inverseDual h X).obj) :
    dualEquiv (inverseDual h X) (linear (bidualIso h X).hom x) φ =
      inverseDualEquiv h X φ x :=
  bidualIso_apply h X x φ

#print axioms CatLib.RightCoaction.dualOf
#print axioms CatLib.RightCoaction.dualOf_eval
#print axioms CatLib.RightCoaction.contract_dualOf
#print axioms CatLib.RightCoaction.bidual_colinear
#print axioms CatLib.HasBijectiveAntipode.counit_inverse
#print axioms CatLib.HasBijectiveAntipode.comul_inverse
#print axioms CatLib.FiniteRightComodule.inverseDual_coefficient
#print axioms CatLib.FiniteRightComodule.bidualIso
#print axioms CatLib.FiniteRightComodule.bidualIso_apply
#print axioms CatLib.coevaluation_congr_dual
#print axioms CatLib.coevaluation_of_pairing

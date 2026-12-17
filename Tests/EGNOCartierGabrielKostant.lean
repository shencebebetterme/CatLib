/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:21:36 +08:00
-/
import CatLib.HopfAlgebra.Cartier.SmashProduct
import CatLib.HopfAlgebra.Cartier.MilnorMoore

/-! EGNO 5.10.2, with the grouplikes and Lie algebra of primitives of H. -/

open CatLib CatLib.Cartier SkewMonoidAlgebra
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing

variable (k H : Type*) [Field k] [CharZero k] [IsAlgClosed k] [Ring H] [HopfAlgebra k H]
  [Coalgebra.IsCocomm k H]
local notation "G" => GroupLike k H
local notation "U" => UniversalEnvelopingAlgebra k (Bialgebra.primitiveLieSubalgebra k H)

noncomputable example : SkewMonoidAlgebra U G ≃ₐc[k] H := smashEquiv k H

example (g : G) (x : U) : smashEquiv k H (single g x) =
    Bialgebra.primitiveEnvelopingMap k H x * g.val := smashEquiv_single k H g x

example (g : G) (x : U) : Coalgebra.comul (R := k) (single g x) =
    TensorProduct.map (lsingle k g) (lsingle k g) (Coalgebra.comul (R := k) x) :=
  comul_single k H g x

noncomputable example [Subsingleton (GroupLike k H)] : U ≃ₐc[k] H := milnorMoore k H

#print axioms Cartier.mem_weightSpace_iff
#print axioms Cartier.mem_square_of_contract
#print axioms Cartier.level_of_word
#print axioms Cartier.mem_primitiveAlgebra_of_level
#print axioms Cartier.identityBlock
#print axioms Cartier.smashMap_injective
#print axioms Cartier.smashMap_surjective
#print axioms Cartier.smashEquiv
#print axioms Cartier.smashEquiv_antipode
#print axioms Cartier.counit_single
#print axioms Cartier.comul_single
#print axioms Cartier.milnorMoore

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:20:51 +08:00
-/
module

public import CatLib.HopfAlgebra.Cartier.IdentityBlock
public import CatLib.HopfAlgebra.WeightDecomposition

/-! # The single-block case of Cartier–Gabriel–Kostant (EGNO 5.10.4) -/

@[expose] public section
noncomputable section
namespace CatLib.Cartier

open Coalgebra
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

variable (k H : Type*) [Field k] [CharZero k] [Ring H] [HopfAlgebra k H] [Coalgebra.IsCocomm k H]
local notation "G" => GroupLike k H
attribute [local instance 100] LieRing.ofAssociativeRing
local notation "U" => UniversalEnvelopingAlgebra k (Bialgebra.primitiveLieSubalgebra k H)
local notation "ιₚ" => Bialgebra.primitiveEnvelopingMap k H

variable [IsAlgClosed k] [Subsingleton (GroupLike k H)]

/-- With no nontrivial grouplikes, the identity block exhausts H. -/
theorem primitiveEnvelopingMap_surjective : Function.Surjective ιₚ := by
  have he : weightSpace (1 : G) = ⊤ := by
    apply top_unique
    rw [← iSup_weightSpace_eq_top k H]
    exact iSup_le fun g => le_of_eq (congrArg weightSpace (Subsingleton.elim g 1))
  rw [identityBlock] at he
  intro y
  exact (show y ∈ (ιₚ).toAlgHom.range.toSubmodule by rw [he]; trivial)

/-- The Milnor–Moore conclusion in the setting of EGNO 5.10.2. -/
def milnorMoore : U ≃ₐc[k] H :=
  BialgEquiv.ofBijective ιₚ
    ⟨Bialgebra.primitiveEnvelopingMap_injective k H, primitiveEnvelopingMap_surjective k H⟩

@[simp] theorem milnorMoore_ι (x : Bialgebra.primitiveLieSubalgebra k H) :
    milnorMoore k H (UniversalEnvelopingAlgebra.ι k x) = x.val :=
  Bialgebra.primitiveEnvelopingMap_ι k H x

end CatLib.Cartier

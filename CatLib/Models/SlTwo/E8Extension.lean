/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 11:51:31 +08:00
-/
module

public import CatLib.Models.SlTwo.E8Associativity
public import CatLib.Models.SlTwo.ExtensionRank
public import CatLib.FusionCategory.FusionChannels.SeparableAlgebra

/-! # The E₈ extension of SU(2) at level twenty-eight

The algebra has one copy of each weight 0, 10, 18, 28. Its four
pairings into the vacuum are nonzero, so every nonzero right ideal
contains the unit. The induction Gram matrix then gives rank eight.
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo.SU2.E8
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

def algebra : Mon (SU2 28) := productData.algebra (data 28).recoupling associative

theorem etale : IsConnectedEtaleAlgebraObject ℂ algebra.X := by
  let : RigidCategory (data 28).recoupling.Space := inferInstanceAs (RigidCategory (SU2 28))
  exact ⟨⟨⟨productData.commutes (channels_symmetric 28) (crossing 28) swap⟩,
    productData.separable (data 28).recoupling associative pairing⟩, productData.connected⟩

theorem mult (i : Weight 28) : Module.finrank ℂ (line 28 i ⟶ algebra.X) =
    if i.val ∈ ({0,10,18,28} : Finset ℕ) then 1 else 0 := by
  refine (productData.multiplicity i).trans ?_
  change (if i ∈ support then 1 else 0) = _
  simp only [support, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
  rfl

theorem rank : Nat.card (SimpleClass (RightModules algebra.X)) = 8 :=
  rank_e8 _ etale.1.2 mult

theorem exists_etale : ∃ A : Mon (SU2 28), IsConnectedEtaleAlgebraObject ℂ A.X ∧
    Nat.card (SimpleClass (RightModules A.X)) = 8 :=
  ⟨algebra, etale, rank⟩

end CatLib.SlTwo.SU2.E8

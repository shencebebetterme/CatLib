/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:02:05 +08:00
-/
module

public import CatLib.Classification.RankTwo.FibonacciBraided
public import CatLib.FusionCategory.EtaleTwists

/-! # Connected étale algebras for the Fibonacci fusion rule

The nontrivial twist is a primitive fifth root, so the involution
condition excludes the nontrivial simple. The argument works equally
for the Yang–Lee conjugates and requires no positivity.
-/

@[expose] public section
namespace CatLib.RankTwo
open CategoryTheory

theorem completelyAnisotropic_of_nonpointed {C : Type*} [Category* C]
    [FusionCategory ℂ C] [BraidedCategory C] (rank : Nat.card (SimpleClass C) = 2)
    (np : ¬ IsPointedTensorCategory (C := C)) : IsCompletelyAnisotropic ℂ C := by
  obtain ⟨N⟩ := (nonpointed_iff_fibonacci rank).mp np
  obtain ⟨r⟩ := N.ribbon
  exact completelyAnisotropic_of_primitive_twists r (by decide : 2 < 5)
    (Fibonacci.twist_primitive_of_nonunit rank np r)

end CatLib.RankTwo

/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:04:10 +08:00
-/
module

public import CatLib.FusionCategory.EtaleSmall
public import CatLib.FusionCategory.Fermionic.IsingGenerator
public import CatLib.FusionCategory.LagrangianTransport
public import CatLib.FusionCategory.Witt.Lagrangian

/-! # Complete anisotropy of all Ising categories

Any proper condensation at Frobenius–Perron dimension four is Lagrangian
and therefore makes the Witt class trivial. This is impossible for a
generator of the Ising subgroup, which has order sixteen.
-/

@[expose] public section
namespace CatLib
open CategoryTheory MonoidalCategory
open scoped CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

theorem completelyAnisotropic_of_four_nonpointed {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type*} [Category* C] [FusionCategory k C] [BraidedCategory C]
    (dim : fusionGlobalFPDim (C := C) k = 4) (np : ¬ IsPointedTensorCategory (C := C)) :
    IsCompletelyAnisotropic k C := by
  let := BraidedFusionCategory.ofExisting k C
  obtain ⟨nd,X,⟨E⟩,gen⟩ := Witt.exists_ising_generator dim np
  intro A m ha
  by_contra ne
  have lag := ha.lagrangian_of_lt_eight nd (by linarith) ne
  have z := (Witt.isCenter_of_lagrangian X _ (lag.map E.equiv)).class_eq_zero
  have sz := Witt.card_isingSubgroup k
  rw [gen,z,Nat.card_zmultiples,addOrderOf_zero] at sz
  norm_num at sz

end CatLib

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:57:01 +08:00
-/
module

public import CatLib.HopfAlgebra.ComoduleTensor.Deligne
public import CatLib.TensorCategory.DeligneRigid

/-! # Monoidal Deligne products of tensor categories (EGNO 4.6.1–2) -/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- An essentially small tensor category has a monoidal Deligne product
with every other such category over the same algebraically closed field.
The tensor structure is the one constructed in EGNO 4.6.1–2. -/
theorem exists_tensorDeligne.{u} (k : Type u) [Field k] [IsAlgClosed k]
    (C D : Type (u+1)) [Category.{u} C] [Category.{u} D]
    [TensorCategory k C] [TensorCategory k D]
    [EssentiallySmall.{u} C] [EssentiallySmall.{u} D] :
    ∃ (P : Type (u+1)) (_ : Category.{u} P) (_ : TensorCategory k P)
      (T : DeligneTensorProduct.{u,u+1} k C D P), Nonempty T.tensor.obj.Monoidal := by
  obtain ⟨P, c, _, _, _, _, ⟨T⟩⟩ := exists_deligneTensorProduct.{u+1,u} k C D
  let := T.productMonoidal
  let := T.productMonoidalPreadditive
  let := T.productRigid (split_of_isAlgClosed C k)
  let := T.productTensor (split_of_isAlgClosed C k)
  exact ⟨P, c, TensorCategory.ofExisting k P, T, ⟨T.productExteriorMonoidal⟩⟩

end CatLib

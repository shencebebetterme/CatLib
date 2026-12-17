/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:55:21 +08:00
-/
module

public import CatLib.HopfAlgebra.ComoduleTensor.FiniteDeligne
public import CatLib.HopfAlgebra.FiniteTakeuchi
public import CatLib.CategoryTheory.Abelian.DeligneTransport
public import CatLib.TensorCategory.DeligneRigid

/-! # Finite Deligne models for the enveloping category and the centers

For a finite category the coend of the basic fiber functor is a finite
coalgebra. The comodule presentation thus provides a *finite* product model
over every field. Over an algebraically closed field apply EGNO 4.6.1–2 to
make the exterior functor strong monoidal.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MatrixCoefficient FiniteAbelianCategory
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

universe u v
variable (k : Type u) [Field k] (C D : Type*) [Category.{u} C] [Category.{u} D]

/-- Finite abelian categories have a finite abelian Deligne product. -/
theorem exists_finiteAbelianDeligne [Abelian C] [Abelian D] [Linear k C] [Linear k D]
    [FiniteAbelianCategory k C] [FiniteAbelianCategory k D] :
    ∃ (P : Type (u+1)) (_ : Category.{u} P) (_ : Abelian P) (_ : Linear k P),
      FiniteAbelianCategory k P ∧ Nonempty (DeligneTensorProduct.{u,v} k C D P) := by
  let := essentiallySmall k C
  let := essentiallySmall k D
  let F := basicFiber k C
  let G := basicFiber k D
  let := hasCoend F
  let := hasCoend G
  have := coend_finiteDimensional F
  have := coend_finiteDimensional G
  have : (equivalence F).functor.Linear k := inferInstanceAs ((comparison F).Linear k)
  have : (equivalence G).functor.Linear k := inferInstanceAs ((comparison G).Linear k)
  let T := FiniteRightComodule.finiteDeligne.{v,u} k (Coend F) (Coend G)
  exact ⟨FiniteRightComodule k (Coend F ⊗[k] Coend G), inferInstance, inferInstance,
    inferInstance, inferInstance, ⟨T.ofEquivalences (equivalence F) (equivalence G)⟩⟩

/-- A monoidal presentation of a finite tensor product, in the universes
needed for the regular enveloping action. -/
theorem exists_finiteTensorDeligne [IsAlgClosed k]
    [FiniteTensorCategory k C] [FiniteTensorCategory k D] :
    ∃ (P : Type (u+1)) (_ : Category.{u} P) (_ : FiniteTensorCategory k P)
      (T : DeligneTensorProduct.{u,u+1} k C D P), Nonempty T.tensor.obj.Monoidal := by
  obtain ⟨P, c, a, l, f, ⟨T⟩⟩ := exists_finiteAbelianDeligne.{u,u+1} k C D
  let := T.productMonoidal
  let := T.productMonoidalPreadditive
  let := T.productRigid (split_of_isAlgClosed C k)
  let := T.productTensor (split_of_isAlgClosed C k)
  exact ⟨P, c, FiniteTensorCategory.ofExisting k P, T, ⟨T.productExteriorMonoidal⟩⟩

end CatLib

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 09:18:40 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.FiniteMonadAlgebras
public import CatLib.CategoryTheory.Monoidal.Bimonad.RightAdjoint
public import CatLib.TensorCategory.Basic
public import CatLib.TensorCategory.TensorStructure

/-! # Tensor categories of algebras for linear Hopf monads -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

namespace Bimonad
variable (k : Type*) [Field k] {C : Type*} [Category* C] [TensorCategory k C]
    (T : Monad C) [IsBimonad T] [T.toFunctor.Additive] [T.toFunctor.Linear k]

instance : MonoidalPreadditive T.Algebra where
  whiskerLeft_zero {X Y Z} := Monad.Algebra.Hom.ext
    (MonoidalPreadditive.whiskerLeft_zero (X := X.A) (Y := Y.A) (Z := Z.A))
  zero_whiskerRight {X Y Z} := Monad.Algebra.Hom.ext
    (MonoidalPreadditive.zero_whiskerRight (X := X.A) (Y := Y.A) (Z := Z.A))
  whiskerLeft_add {X _ _} f g := Monad.Algebra.Hom.ext
    (MonoidalPreadditive.whiskerLeft_add (X := X.A) f.f g.f)
  add_whiskerRight {X _ _} f g := Monad.Algebra.Hom.ext
    (MonoidalPreadditive.add_whiskerRight (X := X.A) f.f g.f)

instance : MonoidalLinear k T.Algebra where
  whiskerLeft_smul X _ _ r f := Monad.Algebra.Hom.ext
    (MonoidalLinear.whiskerLeft_smul X.A r f.f)
  smul_whiskerRight r _ _ f X := Monad.Algebra.Hom.ext
    (MonoidalLinear.smul_whiskerRight r f.f X.A)

variable [RigidCategory T.Algebra]

omit [T.toFunctor.Additive] [T.toFunctor.Linear k] in
include k in
/-- The right adjoint constructed using the fusion operator gives right exactness. -/
theorem rightExact : PreservesFiniteColimits T.toFunctor := by
  let := (adjointData T).2.isLeftAdjoint
  infer_instance

variable [PreservesFiniteColimits T.toFunctor]

theorem tensorAlgebras : IsTensorCategory k T.Algebra := by
  let : LocallyFinite k T.Algebra :=
    { hom_finite := fun _ _ =>
        FiniteDimensional.of_injective (T.forget.mapLinearMap k) T.forget.map_injective
      finite_length := HasFiniteLength.of_faithful_exact k T.forget }
  let : IsMultitensorCategory k T.Algebra := {}
  refine { unit_scalars := ?_ }
  let I := 𝟙_ T.Algebra
  have h := IsTensorCategory.unit_scalars (k := k) (C := C)
  constructor
  · intro r s e
    exact h.injective (End.ext (congrArg (fun f : End I => f.asHom.f) e))
  · intro f
    obtain ⟨r,e⟩ := h.surjective (End.of f.asHom.f)
    exact ⟨r,End.ext (Monad.Algebra.Hom.ext (congrArg End.asHom e))⟩

abbrev algebraCategory : TensorCategory k T.Algebra :=
  let _ := tensorAlgebras k T
  TensorCategory.ofExisting k _

omit [RigidCategory T.Algebra] in
theorem forgetTensor : IsTensorFunctor k T.forget where
  exactSeq _ h := h.map_of_exact _

end Bimonad
end CatLib

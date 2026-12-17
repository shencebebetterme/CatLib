/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 08:00:11 +08:00
-/
module

public import CatLib.CategoryTheory.Semisimple.FiniteFunctorAdjoint
public import CatLib.CategoryTheory.Semisimple.LinearTransformations
public import CatLib.CategoryTheory.Monoidal.LaxTensorLift
public import CatLib.TensorCategory.Module.DoubleDualAction

/-! # The action as a tensor functor to linear endofunctors

For a finite semisimple module category, the action functor
`L : C → Rex_k(M,M)`, `L(X)(m) = X ⊙ m`, admits a left adjoint.
At an endofunctor `P` it corepresents `X ↦ Nat(P,L(X))`.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open scoped MonoidalLeftAction
namespace CatLib
set_option backward.isDefEq.respectTransparency false

namespace LinearAction
attribute [local instance] endofunctorMonoidalCategory
variable (k : Type*) [Field k] (M : Type*) [Category* M] [Abelian M] [Linear k M]

/-- Right-exact linear endofunctors with tensor order `P ⊗ Q = P ∘ Q`. -/
def endofunctors : ObjectProperty (M ⥤ M)ᴹᵒᵖ := fun P => rightExactLinear k M M P.unmop

instance : (endofunctors k M).IsMonoidal where
  prop_unit := ⟨inferInstanceAs (PreservesFiniteColimits (𝟭 M)), inferInstanceAs ((𝟭 M).Linear k)⟩
  prop_tensor _ _ hP hQ := rightExactLinear_comp k M hQ hP

variable (C : Type*) [Category* C] [MonoidalCategory C] [MonoidalLeftAction C M]
  [∀ X : C, PreservesFiniteColimits (actionLeft M X)] [∀ X : C, (actionLeft M X).Linear k]

/-- The action `X ↦ (X ⊙ −)` as a functor into right-exact linear endofunctors. -/
def functor : C ⥤ (endofunctors k M).FullSubcategory :=
  (endofunctors k M).lift (curriedActionMop C M) fun X =>
    ⟨inferInstanceAs (PreservesFiniteColimits (actionLeft M X)), inferInstanceAs ((actionLeft M X).Linear k)⟩

instance : (functor k M C).Monoidal := monoidalLift _ _ _

variable [Preadditive C] [Linear k C]
instance [∀ m : M, (actionRight C m).Additive] : (functor k M C).Additive where
  map_add {_ _ f g} := (endofunctors k M).hom_ext (Quiver.Hom.unmop_inj
    (NatTrans.ext (funext fun m => (actionRight C m).map_add (f := f) (g := g))))

instance [∀ m : M, (actionRight C m).Linear k] : (functor k M C).Linear k where
  map_smul {_ _} f r := (endofunctors k M).hom_ext (Quiver.Hom.unmop_inj
    (NatTrans.ext (funext fun m => (actionRight C m).map_smul r f)))

variable {M}
/-- In a split finite semisimple category, the space of transformations
`P → Q` is finite-dimensional, with one independent component per simple. -/
theorem finiteDimensional [LocallyFinite k M] [Finite (SimpleClass M)]
    (split : IsSplit k M) (ss : ∀ m : M, IsFiniteSemisimple m)
    (P Q : (endofunctors k M).FullSubcategory) : FiniteDimensional k (P ⟶ Q) := by
  let : PreservesFiniteColimits P.obj.unmop := P.property.1
  let : PreservesFiniteColimits Q.obj.unmop := Q.property.1
  let : P.obj.unmop.Linear k := P.property.2
  let : Q.obj.unmop.Linear k := Q.property.2
  let := Abelian.hasFiniteBiproducts (C := M)
  let := preservesBinaryBiproducts_of_preservesBinaryCoproducts P.obj.unmop
  let := preservesBinaryBiproducts_of_preservesBinaryCoproducts Q.obj.unmop
  let := P.obj.unmop.additive_of_preservesBinaryBiproducts
  let := Q.obj.unmop.additive_of_preservesBinaryBiproducts
  let := Semisimple.finiteDimensional_natTrans k split ss P.obj.unmop Q.obj.unmop
  let U := (endofunctors k M).ι ⋙ unmopFunctor _
  let : FiniteDimensional k (U.obj P ⟶ U.obj Q) :=
    inferInstanceAs (FiniteDimensional k (P.obj.unmop ⟶ Q.obj.unmop))
  exact FiniteDimensional.of_injective (U.mapLinearMap k)
    (fun _ _ h => (endofunctors k M).hom_ext (Quiver.Hom.unmop_inj h))

section Adjoint
variable {V : Type*} [Category* V] [Abelian V] [Linear k V] [FiniteAbelianCategory k V]
  [MonoidalCategory V] [MonoidalLeftAction V M] [FiniteAbelianCategory k M]
  [∀ X : V, PreservesFiniteColimits (actionLeft M X)] [∀ X : V, (actionLeft M X).Linear k]
  [∀ m : M, (actionRight V m).Additive] [∀ m : M, (actionRight V m).Linear k]

/-- The action on a split finite semisimple module category has a left adjoint
`G`, characterized by `Hom_C(G(P),X) ≃ Nat(P, X ⊙ −)`, when the acting category
is finite semisimple. -/
theorem isRightAdjoint (split : IsSplit k M) (sm : ∀ m : M, IsFiniteSemisimple m)
    (sv : ∀ X : V, IsFiniteSemisimple X) : (functor k M V).IsRightAdjoint := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := M)
  let (P : (endofunctors k M).FullSubcategory) (X : V) :
      FiniteDimensional k (P ⟶ (functor k M V).obj X) := finiteDimensional k split sm P _
  exact Semisimple.isRightAdjoint k _ sv
end Adjoint

end LinearAction
end CatLib

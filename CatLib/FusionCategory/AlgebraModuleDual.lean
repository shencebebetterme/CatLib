module

public import CatLib.TensorCategory.Module.BimodulePresentation
public import CatLib.TensorCategory.Module.DualRigidity
public import CatLib.FusionCategory.DualUnit

/-! # Duals of module categories presented by separable algebras

For a separable algebra `A` in a fusion category, the dual to `C_A` is
multifusion. Its finite semisimple presentation is the category of left
`A`-actions on right `A`-modules. Under indecomposability the identity
functor has scalar endomorphisms and the dual is fusion.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts
variable (k : Type*) [Field k] {C : Type*} [Category* C] [FusionCategory k C] (A : Mon C)
local notation "RMod" => RightModules A.X
local notation "D" => DualModuleCategory C RMod k
local notation "L" => LeftActionModules RMod A.X

namespace RightModules
instance (X : C) : (actionLeft RMod X).Additive where
  map_add {Y Z f g} := by
    apply Monad.Algebra.Hom.ext
    change 𝟙 X ⊗ₘ (f.f + g.f) = (𝟙 X ⊗ₘ f.f) + (𝟙 X ⊗ₘ g.f)
    simp

instance (X : C) : (actionLeft RMod X).Linear k where
  map_smul {Y Z} f r := by
    apply Monad.Algebra.Hom.ext
    change 𝟙 X ⊗ₘ (r • f.f) = r • (𝟙 X ⊗ₘ f.f)
    simp

end RightModules
namespace DualModuleCategory

/-- Evaluation at `A_A` exhibits `Fun_C(C_A,C_A)` as the category of algebras for
the left action monad on `C_A`. It sends a transformation `α` to `α_A`. -/
def algebraPresentation : D ≌ L :=
  (unmopEquiv _).trans ((tensorByBimodule.bimoduleEquivalence k A A).symm.trans
    (Bimodule.actionModuleEquivalence A A))

instance : (algebraPresentation k A).functor.Additive where
  map_add {F G f g} := by apply Monad.Algebra.Hom.ext; apply Monad.Algebra.Hom.ext; rfl

instance : (algebraPresentation k A).functor.Linear k where
  map_smul {F G} f r := by apply Monad.Algebra.Hom.ext; apply Monad.Algebra.Hom.ext; rfl

/-- The dual of `C_A` is abelian for any internal algebra, without separability. -/
@[instance_reducible] def algebraModuleAbelian : Abelian D := by
  letI : PreservesFiniteColimits (actionLeft RMod A.X) := (actionLeft_exact A.X).2
  let e := algebraPresentation k A
  letI : HasFiniteProducts D := ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence e.functor⟩
  exact abelianOfEquivalence e.functor

/-- The actual composition tensor on the dual of `C_A` is multifusion for every
separable algebra in a fusion category, over any field. -/
@[instance_reducible] def algebraModuleMultifusion (sep : IsSeparableAlgebraObject A.X) : MultifusionCategory k D := by
  letI := algebraModuleAbelian k A
  letI := RightModules.finiteAbelian_of_separable k A.X sep
  let s := RightModules.semisimple_of_fusion k sep
  letI : PreservesFiniteColimits (actionLeft RMod A.X) := (actionLeft_exact A.X).2
  letI := LeftActionModules.finiteAbelian (M := RMod) k A.X sep s
  letI := dualModuleCategoryRigid k C RMod s
  let e := algebraPresentation k A
  have ss := isFiniteSemisimple_of_equivalence e (LeftActionModules.semisimple RMod A.X k sep s)
  letI : Finite (SimpleClass L) := FiniteAbelianCategory.finite_simples (k := k)
  letI : Finite (SimpleClass D) := Finite.of_equiv (SimpleClass L) (SimpleClass.equivOfEquivalence e).symm
  letI : LocallyFinite k D := {
    hom_finite := fun X Y => FiniteDimensional.of_injective (e.functor.mapLinearMap k) e.functor.map_injective
    finite_length := fun X => (ss X).hasFiniteLength }
  letI : IsMultitensorCategory k D := {}
  letI := IsMultifusionCategory.ofSemisimple k D ss
  exact MultifusionCategory.ofExisting k D

/-- Over an algebraically closed field, a nonzero indecomposable `C_A` has
a fusion dual for every separable `A`. Its tensor unit is `Id_{C_A}`. -/
@[instance_reducible] def algebraModuleFusion [IsAlgClosed k] [Nonempty (SimpleClass RMod)]
    (sep : IsSeparableAlgebraObject A.X) (irr : IsIndecomposableSemisimpleAction (C := C) (M := RMod)) :
    FusionCategory k D := by
  letI := algebraModuleMultifusion k A sep
  letI := (algebraModuleMultifusion k A sep).rigid
  have eq := dualUnitEndEquiv k irr (RightModules.semisimple_of_fusion k sep)
  have scalars (r : k) : eq r = algebraMap k (End (𝟙_ D)) r := by simpa using eq.commutes r
  letI : IsFusionCategory k D :=
    { (inferInstance : IsMultifusionCategory k D) with
      unit_scalars := (funext scalars : (⇑eq) = _) ▸ eq.bijective }
  exact FusionCategory.ofExisting k D

end DualModuleCategory
end CatLib

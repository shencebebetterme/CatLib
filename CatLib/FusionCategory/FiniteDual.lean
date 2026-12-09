module

public import CatLib.FusionCategory.AlgebraModuleDual
public import CatLib.TensorCategory.Module.MoritaTransport
public import CatLib.TensorCategory.Module.Reconstruction
public import CatLib.CategoryTheory.Abelian.FiniteMonadAlgebras

/-! # Finiteness of dual tensor categories

The category of `(A,B)`-bimodules is finite abelian for arbitrary internal
algebras in a fusion category. For a finite semisimple module category
`M`, reconstruction and Eilenberg–Watts apply this to the dual category
`Fun_C(M,M)`. Its tensor product is composition and its duals are adjoints.
See EGNO, *Tensor Categories*, §§7.11–7.12.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
set_option backward.isDefEq.respectTransparency false
universe v u w
variable (k : Type*) [Field k] {C : Type u} [Category.{v} C] [FusionCategory k C]

/-- For every internal algebra `A`, the category of right modules `C_A` is finite abelian. -/
theorem RightModules.finiteAbelian (A : Mon C) : FiniteAbelianCategory k (RightModules A.X) :=
  MonadAlgebras.finiteAbelian k (rightModuleMonad A.X)

/-- The category of left `A`-actions in `C_B` is finite abelian for all internal algebras
`A,B`. A free bimodule on a projective generator of `C_B` is a projective generator. -/
theorem LeftActionModules.finiteAbelianBimodules (A B : Mon C) :
    letI : PreservesFiniteColimits (actionLeft (RightModules B.X) A.X) := (actionLeft_exact A.X).2
    FiniteAbelianCategory k (LeftActionModules (RightModules B.X) A.X) := by
  let := RightModules.finiteAbelian k B
  let : PreservesFiniteColimits (actionLeft (RightModules B.X) A.X) := (actionLeft_exact A.X).2
  exact MonadAlgebras.finiteAbelian k (leftActionMonad (RightModules B.X) A.X)

namespace DualModuleCategory
variable {M : Type w} [Category.{v} M] [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
  [MonoidalLeftAction C M] [LinearModuleCategory C M k]
local notation "D" => DualModuleCategory C M k

/-- For a finite semisimple module category the composition tensor on
`Fun_C(M,M)` is finite multitensor over any field. -/
@[instance_reducible] def finiteMultitensor (ss : ∀ m : M, IsFiniteSemisimple m) :
    FiniteMultitensorCategory k D := by
  classical
  obtain ⟨A,T⟩ := Classical.indefiniteDescription _ (ModuleInternalHom.exists_moduleEquivalence (C := C) k ss)
  let E := T.some
  let : E.toFunctor.Linear k := ModuleFunctor.linearOfAction k E.toModuleFunctor
  let R := RightModules A.X
  let : PreservesFiniteColimits (actionLeft R A.X) := (actionLeft_exact A.X).2
  let := LeftActionModules.finiteAbelianBimodules k A A
  let e := (E.dualEquivalence k).trans (algebraPresentation k A)
  let : HasFiniteProducts D := ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence e.functor⟩
  let := abelianOfEquivalence e.functor
  let : e.functor.Linear k :=
    inferInstanceAs (((E.dualEquivalence k).functor ⋙ (algebraPresentation k A).functor).Linear k)
  let := FiniteAbelianCategory.ofLinearEquivalence k e
  let := dualModuleCategoryRigid k C M ss
  let : IsMultitensorCategory k D := {}
  exact FiniteMultitensorCategory.ofExisting k D

/-- For nonzero indecomposable finite semisimple `M`, the dual tensor category is
finite over any algebraically closed field, with unit `Id_M` and `End(Id_M) ≅ k`. -/
@[instance_reducible] def finiteTensor [IsAlgClosed k] [Nonempty (SimpleClass M)]
    (ss : ∀ m : M, IsFiniteSemisimple m)
    (irr : IsIndecomposableSemisimpleAction (C := C) (M := M)) : FiniteTensorCategory k D := by
  let := finiteMultitensor (C := C) k ss
  let := (finiteMultitensor (C := C) k ss).rigid
  let eq := dualUnitEndEquiv k irr ss
  have scalar (r : k) : eq r = algebraMap k (End (𝟙_ D)) r := by simpa using eq.commutes r
  let : IsTensorCategory k D := {
    (inferInstance : IsMultitensorCategory k D) with
    unit_scalars := (funext scalar : (⇑eq) = _) ▸ eq.bijective }
  exact FiniteTensorCategory.ofExisting k D

end DualModuleCategory
end CatLib

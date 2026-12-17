/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 04:05:47 +08:00
-/
module

public import CatLib.TensorCategory.Module.RegularActionLinear
public import CatLib.TensorCategory.Module.DoubleDualAction
public import CatLib.TensorCategory.Module.Precomposition
public import CatLib.TensorCategory.Module.RegularDual

/-! # Double duality on the regular module category

For the regular action the canonical tensor functor `C → (C*_C)*_C` is an
equivalence. Evaluating a dual functor at the tensor unit identifies its orbit
with `C`. Equivariant transformations on the double dual can therefore be
recovered after restriction to this orbit.
-/

@[expose] public section
noncomputable section
namespace CatLib.DualModuleCategory
open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
variable (k : Type*) [Field k] (C : Type*) [Category* C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
local notation "D" => DualModuleCategory C C k
local notation "DD" => DualModuleCategory D C k

/-- The orbit functor for the dual action at `𝟙_C` is an equivalence. For the
right translation `R_X`, the comparison `R_X(𝟙) ≅ X` is the left unitor. -/
theorem regularOrbitIsEquivalence :
    (actionRight D (𝟙_ C)).IsEquivalence := by
  let T := ModuleFunctor.regularExactAction k C ⋙ (mopEquiv _).functor
  let E := actionRight D (𝟙_ C)
  let s : T ⋙ E ≅ 𝟭 C := NatIso.ofComponents (fun X => λ_ X) (by
    intro X Y f
    exact leftUnitor_naturality f)
  let : (T ⋙ E).IsEquivalence := Functor.isEquivalence_of_iso s.symm
  exact Functor.isEquivalence_of_comp_left T E

/-- For the regular module, the canonical functor `X ↦ (m ↦ X ⊗ m)` to the
double dual is a tensor equivalence over any field. -/
theorem regularDoubleDualIsEquivalence : (doubleDualAction k C C).IsEquivalence := by
  let E := actionRightModuleFunctor (C := D) (𝟙_ C)
  let : E.toFunctor.IsEquivalence := regularOrbitIsEquivalence k C
  let w := ModuleFunctor.precomposeFullyFaithful (P := C) E
  let : (ModuleFunctor.precompose E C).Full := w.full
  let : (ModuleFunctor.precompose E C).Faithful := w.faithful
  let U := (unmopEquiv _).functor ⋙ (rightExactModuleFunctor D C C k).ι ⋙
    ModuleFunctor.precompose E C ⋙ (ModuleFunctor.regularEquivalence D C).functor
  let F := doubleDualAction k C C
  let s : F ⋙ U ≅ 𝟭 C := NatIso.ofComponents (fun X => ρ_ X) (by
    intro X Y f
    exact rightUnitor_naturality f)
  let : (F ⋙ U).IsEquivalence := Functor.isEquivalence_of_iso s.symm
  let : U.EssSurj := ⟨fun X => ⟨F.obj X, ⟨s.app X⟩⟩⟩
  let : U.IsEquivalence := { }
  exact Functor.isEquivalence_of_comp_right F U

end CatLib.DualModuleCategory

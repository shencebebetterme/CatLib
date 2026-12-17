/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:53:33 +08:00
-/
module

public import CatLib.TensorCategory.Module.PostcompositionExact

/-! # Precomposition by the reverse dual (EGNO 7.12.16)

In the target of (7.36) the acting tensor category is the *reverse*
of the dual. Precomposition on `Fun_C(M,N)` is therefore a left action.
-/

@[expose] public section
noncomputable section
namespace CatLib.DualModuleCategory

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open RightExactModuleFunctor
open scoped MonoidalLeftAction
attribute [local instance] endofunctorMonoidalCategory
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] (C M N : Type*) [Category* C] [MonoidalCategory C]
    [Category* M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [Category* N] [Abelian N] [Linear k N] [MonoidalLeftAction C N]

local notation "E" => RightExactModuleFunctor C M M k
local notation "D" => (DualModuleCategory C M k)ᴹᵒᵖ
local notation "R" => RightExactModuleFunctor C M N k

/-- Precompose with a module endofunctor of the source. -/
def preToEnd : D ⥤ (R ⥤ R)ᴹᵒᵖ :=
  (mopMopEquivalence E).functor ⋙ (RightExactModuleFunctor.composition k C M M N).flip ⋙
    mopFunctor _

/-- The unit acts through the left unitor of functor composition. -/
def preUnit : 𝟭 R ≅ precompose N (𝟙_ E) :=
  NatIso.ofComponents (fun H => ObjectProperty.isoMk _ (ModuleFunctor.idComp H.obj).symm)
    (by
      intro H I f
      apply ObjectProperty.hom_ext
      apply ModuleFunctor.Hom.ext
      ext m
      change f.hom.hom.app m ≫ 𝟙 _ = 𝟙 _ ≫ f.hom.hom.app m
      simp)

/-- Consecutive precompositions are compared by the inverse associator. -/
def preTensor (F G : D) :
    precompose N G.unmop.unmop ⋙ precompose N F.unmop.unmop ≅
      precompose N (F ⊗ G).unmop.unmop :=
  NatIso.ofComponents (fun H => ObjectProperty.isoMk _
    (ModuleFunctor.compAssoc F.unmop.unmop.obj G.unmop.unmop.obj H.obj).symm) (by
      intro H I f
      apply ObjectProperty.hom_ext
      apply ModuleFunctor.Hom.ext
      ext m
      change f.hom.hom.app _ ≫ 𝟙 _ = 𝟙 _ ≫ f.hom.hom.app _
      simp)

instance preToEnd_monoidal : (preToEnd k C M N).Monoidal :=
  Functor.CoreMonoidal.toMonoidal {
    εIso := (preUnit k C M N).mop
    μIso F G := (preTensor k C M N F G).mop
    μIso_hom_natural_left := by
      intro F G f H
      apply Quiver.Hom.unmop_inj
      apply NatTrans.ext
      funext B
      apply ObjectProperty.hom_ext
      apply ModuleFunctor.Hom.ext
      ext m
      change B.obj.toFunctor.map (H.unmop.unmop.obj.toFunctor.map (f.unmop.unmop.hom.hom.app m)) ≫
        𝟙 _ = 𝟙 _ ≫ B.obj.toFunctor.map (H.unmop.unmop.obj.toFunctor.map (f.unmop.unmop.hom.hom.app m))
      simp
    μIso_hom_natural_right := by
      intro F G H f
      apply Quiver.Hom.unmop_inj
      apply NatTrans.ext
      funext B
      apply ObjectProperty.hom_ext
      apply ModuleFunctor.Hom.ext
      ext m
      change B.obj.toFunctor.map (f.unmop.unmop.hom.hom.app _) ≫ 𝟙 _ =
        𝟙 _ ≫ B.obj.toFunctor.map (f.unmop.unmop.hom.hom.app _)
      simp
    associativity := by
      intro F G H
      apply Quiver.Hom.unmop_inj
      apply NatTrans.ext
      funext B
      apply ObjectProperty.hom_ext
      apply ModuleFunctor.Hom.ext
      ext m
      change 𝟙 _ ≫ 𝟙 _ ≫ B.obj.toFunctor.map (𝟙 _) = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
      simp
    left_unitality := by
      intro F
      apply Quiver.Hom.unmop_inj
      apply NatTrans.ext
      funext B
      apply ObjectProperty.hom_ext
      apply ModuleFunctor.Hom.ext
      ext m
      change 𝟙 _ = 𝟙 _ ≫ 𝟙 _ ≫ B.obj.toFunctor.map (𝟙 _)
      simp
    right_unitality := by
      intro F
      apply Quiver.Hom.unmop_inj
      apply NatTrans.ext
      funext B
      apply ObjectProperty.hom_ext
      apply ModuleFunctor.Hom.ext
      ext m
      change 𝟙 _ = 𝟙 _ ≫ 𝟙 _ ≫ B.obj.toFunctor.map (𝟙 _)
      simp }

/-- The action `F ⊙ H = H ∘ F` of the tensor reverse of the dual. -/
instance precompositionAction : MonoidalLeftAction D R :=
  actionOfMonoidalFunctorToEndofunctorMop (preToEnd k C M N)

theorem actionRight_precomposition (H : R) :
    actionRight D H = (mopMopEquivalence E).functor ⋙ postcompose M H := rfl

theorem actionLeft_precomposition (F : D) :
    actionLeft R F = precompose N F.unmop.unmop := rfl

end CatLib.DualModuleCategory

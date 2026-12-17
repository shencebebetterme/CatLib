/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:50:11 +08:00
-/
module

public import CatLib.TensorCategory.Module.DualExactAction
public import CatLib.TensorCategory.Module.ExactDual

/-! # The dual action by postcomposition (EGNO 7.12.14)

The dual category acts on module functors into the chosen module category
by ordinary postcomposition. Its action on objects and on morphisms is the
composition bifunctor of §7.11.3.
-/

@[expose] public section
noncomputable section
namespace CatLib.DualModuleCategory

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open RightExactModuleFunctor
open scoped MonoidalLeftAction
attribute [local instance] endofunctorMonoidalCategory
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] (C N M : Type*) [Category* C] [MonoidalCategory C]
    [Category* N] [Abelian N] [Linear k N] [MonoidalLeftAction C N]
    [Category* M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]

local notation "D" => DualModuleCategory C M k
local notation "R" => RightExactModuleFunctor C N M k

/-- The endofunctor-valued action of the dual on the category of module functors. -/
def postToEnd : D ⥤ (R ⥤ R)ᴹᵒᵖ :=
  unmopFunctor _ ⋙ RightExactModuleFunctor.composition k C N M M ⋙ mopFunctor _

/-- The identity acts by the right unitor of functor composition. -/
def postUnit : 𝟭 R ≅ postcompose N (𝟙_ (RightExactModuleFunctor C M M k)) :=
  NatIso.ofComponents (fun H => ObjectProperty.isoMk _ (ModuleFunctor.compId H.obj).symm)
    (by
      intro H I f
      apply ObjectProperty.hom_ext
      apply ModuleFunctor.Hom.ext
      ext n
      change f.hom.hom.app n ≫ 𝟙 _ = 𝟙 _ ≫ f.hom.hom.app n
      simp)

/-- Successive postcompositions associate by the composition associator. -/
def postTensor (F G : D) :
    postcompose N G.unmop ⋙ postcompose N F.unmop ≅ postcompose N (F ⊗ G).unmop :=
  NatIso.ofComponents (fun H => ObjectProperty.isoMk _
    (ModuleFunctor.compAssoc H.obj G.unmop.obj F.unmop.obj)) (by
      intro H I f
      apply ObjectProperty.hom_ext
      apply ModuleFunctor.Hom.ext
      ext n
      change F.unmop.obj.toFunctor.map (G.unmop.obj.toFunctor.map (f.hom.hom.app n)) ≫ 𝟙 _ =
        𝟙 _ ≫ F.unmop.obj.toFunctor.map (G.unmop.obj.toFunctor.map (f.hom.hom.app n))
      simp)

instance postToEnd_monoidal : (postToEnd k C N M).Monoidal :=
  Functor.CoreMonoidal.toMonoidal {
    εIso := (postUnit k C N M).mop
    μIso F G := (postTensor k C N M F G).mop
    μIso_hom_natural_left := by
      intro F G f H
      apply Quiver.Hom.unmop_inj
      apply NatTrans.ext
      funext B
      apply ObjectProperty.hom_ext
      apply ModuleFunctor.Hom.ext
      ext n
      change f.unmop.hom.hom.app _ ≫ 𝟙 _ = 𝟙 _ ≫ f.unmop.hom.hom.app _
      simp
    μIso_hom_natural_right := by
      intro F G H f
      apply Quiver.Hom.unmop_inj
      apply NatTrans.ext
      funext B
      apply ObjectProperty.hom_ext
      apply ModuleFunctor.Hom.ext
      ext n
      change H.unmop.obj.toFunctor.map (f.unmop.hom.hom.app _) ≫ 𝟙 _ =
        𝟙 _ ≫ H.unmop.obj.toFunctor.map (f.unmop.hom.hom.app _)
      simp
    associativity := by
      intro F G H
      apply Quiver.Hom.unmop_inj
      apply NatTrans.ext
      funext B
      apply ObjectProperty.hom_ext
      apply ModuleFunctor.Hom.ext
      ext n
      change 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ F.unmop.obj.toFunctor.map (𝟙 _) ≫ 𝟙 _
      simp
    left_unitality := by
      intro F
      apply Quiver.Hom.unmop_inj
      apply NatTrans.ext
      funext B
      apply ObjectProperty.hom_ext
      apply ModuleFunctor.Hom.ext
      ext n
      change 𝟙 _ = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
      simp
    right_unitality := by
      intro F
      apply Quiver.Hom.unmop_inj
      apply NatTrans.ext
      funext B
      apply ObjectProperty.hom_ext
      apply ModuleFunctor.Hom.ext
      ext n
      change 𝟙 _ = F.unmop.obj.toFunctor.map (𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _
      simp }

/-- The action `F ⊙ H = F ∘ H`, with composition in the book's order. -/
instance postcompositionAction : MonoidalLeftAction D R :=
  actionOfMonoidalFunctorToEndofunctorMop (postToEnd k C N M)

theorem actionRight_postcomposition (H : R) :
    actionRight D H = unmopFunctor _ ⋙ precompose M H := rfl

theorem actionLeft_postcomposition (F : D) :
    actionLeft R F = postcompose N F.unmop := rfl

end CatLib.DualModuleCategory

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 21:35:03 +08:00
-/
module

public import CatLib.TensorCategory.Module.IdentityRestriction
public import CatLib.TensorCategory.RelativeSequence.TargetExactness
public import CatLib.TensorCategory.RelativeSequence.FromKernel
public import CatLib.TensorCategory.RelativeSequence.DualEvaluation

/-! # Comparing a free right action to canonical right multiplication -/

@[expose] public section
noncomputable section
namespace CatLib.RelativeSequence.ExteriorRight
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open Functor.OplaxLeftLinear Functor.LaxLeftLinear Functor.LeftLinear
set_option maxRecDepth 4600
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
universe l u v w
open MonoidalOpposite
open scoped CategoryTheory.Prod MonoidalRightAction
attribute [local instance] Abelian.hasFiniteBiproducts endofunctorMonoidalCategory
set_option backward.isDefEq.respectTransparency false
open FreeModulePresentation
variable {k : Type v} [Field k] {Q L : Type*} {W : Type (v+1)}
    [Category.{v} Q] [Category.{v} L] [Category.{v} W]
    [FiniteTensorCategory k Q]
    [Abelian L] [Linear k L] [Abelian W] [Linear k W]
    (T : DeligneTensorProduct.{v,v+1} k Q L W)
    (s : MonoidalLeftAction Qᴹᵒᵖ W) (K : L ⥤ W)
    (p : letI := s
         FreeModulePresentation.pair Qᴹᵒᵖ K ≅ ((unmopFunctor Q).prod (𝟭 L)) ⋙ T.tensor.obj)

attribute [local instance] reverseAbelian

/-- Identify the canonical right action with a given one on the same
Deligne product. The comparison on the generating family suffices. -/
@[instance_reducible] def rightComparisonOfAction
    (r : letI := s; ∀ X : Qᴹᵒᵖ, rightExactLinear k W W (actionLeft W X)) :
    letI := rightAction T
    @Functor.LeftLinear W W _ _ (𝟭 W) Qᴹᵒᵖ _ _ (rightAction T) (s) := by
  let := rightAction T
  let I := slice T
  have l (X : Qᴹᵒᵖ) : rightExactLinear k W W (actionLeft W X) := rex T X.unmop
  let z : FreeModulePresentation.pair Qᴹᵒᵖ I ≅ ((unmopFunctor Q).prod (𝟭 L)) ⋙ T.tensor.obj := by
    refine NatIso.ofComponents (fun u => sliceComp T u.1.unmop u.2) ?_
    rintro ⟨X,m⟩ ⟨Y,n⟩ ⟨g,h⟩
    have u :
        (g ⊵ₗ (slice T).obj m) ≫ (sliceComp T Y.unmop m).hom =
          (sliceComp T X.unmop m).hom ≫ T.tensor.obj.map (g.unmop ×ₘ 𝟙 m) :=
      NatTrans.congr_app ((sliceIso T).hom.naturality g.unmop) m
    have w : Y ⊴ₗ (slice T).map h ≫ (sliceComp T Y.unmop n).hom =
        (sliceComp T Y.unmop m).hom ≫ T.tensor.obj.map (𝟙 Y.unmop ×ₘ h) :=
      ((sliceIso T).hom.app Y.unmop).naturality h
    change (g ⊙ₗₘ I.map h) ≫ (sliceComp T Y.unmop n).hom =
      (sliceComp T X.unmop m).hom ≫ T.tensor.obj.map (g.unmop ×ₘ h)
    erw [actionHom_def,Category.assoc,w,← Category.assoc,u,Category.assoc,← T.tensor.obj.map_comp]
    simp
  exact (@IsFree.hasLineator k _ Qᴹᵒᵖ L W _ _ _ _ (rightAction T) _ _ _ _ _ _
    W _ _ _ (s) I (free T) l r K (𝟭 W)
    ⟨inferInstanceAs (PreservesFiniteColimits (𝟭 W)),inferInstance⟩ ((FreeModulePresentation.pair Qᴹᵒᵖ I).rightUnitor ≪≫ z ≪≫ p.symm)).some

section
variable {k : Type v} [Field k] {Q B L : Type*} {W : Type (v+1)}
    [Category.{v} Q] [Category.{v} B] [Category.{v} L] [Category.{v} W]
    [FiniteTensorCategory k Q] [FiniteTensorCategory k B]
    [Abelian L] [Linear k L] [Abelian W] [Linear k W]
    [MonoidalLeftAction B W] [LinearModuleCategory B W k]
    (T : DeligneTensorProduct.{v,v+1} k Q L W)
    (f : Qᴹᵒᵖ ⥤ B) [f.Monoidal] (K : L ⥤ W)
    (p : letI := RestrictAction.action f W
         FreeModulePresentation.pair Qᴹᵒᵖ K ≅ ((unmopFunctor Q).prod (𝟭 L)) ⋙ T.tensor.obj)


/-- Identify the canonical right action with a given one on the same
Deligne product. The comparison on the generating family suffices. -/
@[instance_reducible] def rightComparison :
    letI := rightAction T
    @Functor.LeftLinear W W _ _ (𝟭 W) Qᴹᵒᵖ _ _ (rightAction T) (RestrictAction.action f W) := by
  exact rightComparisonOfAction T (RestrictAction.action f W) K p fun X =>
    ⟨(actionLeft_exact (M := W) (f.obj X)).2,LinearModuleCategory.linear_left (f.obj X)⟩

end

end CatLib.RelativeSequence.ExteriorRight

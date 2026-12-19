/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 22:02:08 +08:00
-/
module

public import CatLib.TensorCategory.Module.RestrictionSquare
public import CatLib.TensorCategory.Module.IdentityEquivalence

/-! # Restricting module actions along a triangle of tensor functors -/

@[expose] public section
noncomputable section
namespace CatLib.RestrictAction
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
open Functor.LaxMonoidal Functor.OplaxMonoidal IdentityLineator
variable {B D E : Type*} [Category* B] [Category* D] [Category* E]
    [MonoidalCategory B] [MonoidalCategory D] [MonoidalCategory E]
    (F : B ⥤ E) (G : D ⥤ E) (H : B ⥤ D) [F.Monoidal] [G.Monoidal] [H.Monoidal]
    (z : H ⋙ G ≅ F) [z.hom.IsMonoidal]
    (N : Type*) [Category* N] [MonoidalLeftAction E N]

set_option quotPrecheck false
local notation "S" => action F N
local notation "T" => (letI := action G N; action H N)

theorem triangle_unit :
    z.hom.app (𝟙_ B) ≫ η F = η (H ⋙ G) := by
  apply (cancel_epi (ε (H ⋙ G))).mp
  rw [← Category.assoc,NatTrans.IsMonoidal.unit,Functor.Monoidal.ε_η,Functor.Monoidal.ε_η]

theorem triangle_tensor (X Y : B) :
    z.hom.app (X ⊗ Y) ≫ δ F X Y =
      δ (H ⋙ G) X Y ≫ (z.hom.app X ⊗ₘ z.hom.app Y) := by
  apply (cancel_epi (μ (H ⋙ G) X Y)).mp
  rw [← Category.assoc,NatTrans.IsMonoidal.tensor,Category.assoc,Functor.Monoidal.μ_δ,
    Category.comp_id,Functor.Monoidal.μ_δ_assoc]

/-- A triangle of tensor functors gives an equivariant identity between
the one-step and two-step restricted actions. -/
def triangle : Comparison (S) := by
  letI u : @Functor.LaxLeftLinear N N _ _ (𝟭 N) B _ _ (S) (T) :=
    @Functor.LaxLeftLinear.mk N N _ _ (𝟭 N) B _ _ (S) (T)
      (fun X n => z.hom.app X ⊵ₗ n)
      (by
        intro X Y f n
        change G.map (H.map f) ⊵ₗ n ≫ z.hom.app Y ⊵ₗ n =
          z.hom.app X ⊵ₗ n ≫ F.map f ⊵ₗ n
        rw [← comp_actionHomLeft,← comp_actionHomLeft]
        exact congrArg (fun g => g ⊵ₗ n) (z.hom.naturality f))
      (by intro X n m g; exact action_exchange (z.hom.app X) g)
      (by
        intro X Y n
        change z.hom.app (X ⊗ Y) ⊵ₗ n ≫ δ F X Y ⊵ₗ n ≫
            (αₗ (F.obj X) (F.obj Y) n).hom =
          (letI := action G N; letI := action H N; (αₗ X Y n).hom) ≫
            G.obj (H.obj X) ⊴ₗ z.hom.app Y ⊵ₗ n ≫
            z.hom.app X ⊵ₗ (F.obj Y ⊙ₗ n)
        rw [nested_assoc H G,← comp_actionHomLeft_assoc,triangle_tensor,comp_actionHomLeft,
          Category.assoc,Category.assoc]
        exact congrArg (_ ≫ ·) (tensor_act (z.hom.app X) (z.hom.app Y) n))
      (by
        intro n
        change (letI := action G N; letI := action H N; (λₗ[B] n).hom) =
          z.hom.app (𝟙_ B) ⊵ₗ n ≫ η F ⊵ₗ n ≫ (λₗ[E] n).hom
        rw [nested_unit H G,← comp_actionHomLeft_assoc,triangle_unit])
  exact ⟨T,@ModuleInternalHom.leftLinearOfIsIso B N _ _ _ (S) N _ (T) (𝟭 N) u
    (fun X n => inferInstanceAs (IsIso (z.hom.app X ⊵ₗ n)))⟩

end CatLib.RestrictAction

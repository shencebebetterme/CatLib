/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 22:16:12 +08:00
-/
module

public import CatLib.TensorCategory.Module.ExtensionUniqueness
public import CatLib.TensorCategory.Module.DualTriangle

/-! # Transporting the slice comparison through a square of tensor functors -/

@[expose] public section
noncomputable section
namespace CatLib.ExtensionLift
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
open IdentityLineator RestrictAction RightExactModuleFunctor
variable {k : Type l} [Field k] {A B D E M N : Type*}
    [Category.{v} A] [Category.{v} B] [Category.{v} D] [Category* E]
    [Category.{v} M] [Category.{v} N]
    [MonoidalCategory A] [MonoidalCategory B] [MonoidalCategory D] [MonoidalCategory E]
    [RightRigidCategory B]
    [Abelian M] [Linear k M] [Abelian N] [Linear k N]
    [MonoidalLeftAction A M] [MonoidalLeftAction E N]
    (F : B ⥤ E) (G : D ⥤ E) (H : B ⥤ D) [F.Monoidal] [G.Monoidal] [H.Monoidal]
    (z : H ⋙ G ≅ F) [z.hom.IsMonoidal]
    (i : A ⥤ B) (j : A ⥤ D) [i.Monoidal] [j.Monoidal]
    (p : i ⋙ H ≅ j)
    (J : M ⥤ N)
    (x : letI := action F N; letI := action i N; J.LeftLinear A)
    (y : letI := action G N; letI := action j N; J.LeftLinear A)
set_option quotPrecheck false
local notation "T" => triangleDual F G H z N k
local notation "a₀" => (letI := action F N; letI := action i N; letI := x; μₗ (C := A) J)
local notation "b₀" => (letI := action G N; letI := action j N; letI := y; μₗ (C := A) J)

omit [Abelian M] [Linear k M] in
theorem lineator_square
    (h : ∀ a m, z.hom.app (i.obj a) ⊵ₗ J.obj m ≫ a₀ a m =
      G.map (p.hom.app a) ⊵ₗ J.obj m ≫ b₀ a m)
    (P : letI := action G N; DualModuleCategory D N k)
    (a : A) (m : M) :
    letI := action G N
    letI := action F N
    z.hom.app (i.obj a) ⊵ₗ P.unmop.obj.toFunctor.obj (J.obj m) ≫
        μₗ ((T).obj P).unmop.obj.toFunctor (i.obj a) (J.obj m) ≫
        P.unmop.obj.toFunctor.map (a₀ a m) =
      G.map (p.hom.app a) ⊵ₗ P.unmop.obj.toFunctor.obj (J.obj m) ≫
        μₗ P.unmop.obj.toFunctor (j.obj a) (J.obj m) ≫
        P.unmop.obj.toFunctor.map (b₀ a m) := by
  let := action G N
  let := action F N
  let S := action F N
  let U := action H N
  let d := triangle F G H z N
  let u := iso S U d.linear (i.obj a) (P.unmop.obj.toFunctor.obj (J.obj m))
  have w := change_map S U d.linear ((dualTensorFunctor k H N).obj P).unmop.obj (i.obj a)
    (J.obj m)
  change u.hom ≫ _ ≫ _ = _
  erw [w,Category.assoc,u.hom_inv_id_assoc, Category.assoc]
  change μₗ P.unmop.obj.toFunctor (H.obj (i.obj a)) (J.obj m) ≫
      P.unmop.obj.toFunctor.map (z.hom.app (i.obj a) ⊵ₗ J.obj m) ≫ _ = _
  rw [← P.unmop.obj.toFunctor.map_comp,h,P.unmop.obj.toFunctor.map_comp]
  exact (μₗ_naturality_left_assoc P.unmop.obj.toFunctor (p.hom.app a) (J.obj m) _).symm

/-- If the two triangles agree on the slice, the transported endofunctor
retains its A-linear comparison there. -/
theorem transport_square
    (h : ∀ a m, z.hom.app (i.obj a) ⊵ₗ J.obj m ≫ a₀ a m =
      G.map (p.hom.app a) ⊵ₗ J.obj m ≫ b₀ a m)
    (P : letI := action G N; DualModuleCategory D N k)
    (X : DualModuleCategory A M k)
    (t : letI := action G N; J ⋙ P.unmop.obj.toFunctor ⟶ X.unmop.obj.toFunctor ⋙ J)
    (e : letI := action G N
         ∀ a m, (μₗ P.unmop.obj.toFunctor (j.obj a) (J.obj m) ≫
           P.unmop.obj.toFunctor.map (b₀ a m)) ≫ t.app (a ⊙ₗ m) =
           G.obj (j.obj a) ⊴ₗ t.app m ≫ b₀ a (X.unmop.obj.toFunctor.obj m) ≫
             J.map (μₗ X.unmop.obj.toFunctor a m)) :
    letI := action G N
    letI := action F N
    ∀ a m, (μₗ ((T).obj P).unmop.obj.toFunctor (i.obj a) (J.obj m) ≫
      P.unmop.obj.toFunctor.map (a₀ a m)) ≫ t.app (a ⊙ₗ m) =
      F.obj (i.obj a) ⊴ₗ t.app m ≫ a₀ a (X.unmop.obj.toFunctor.obj m) ≫
        J.map (μₗ X.unmop.obj.toFunctor a m) := by
  let := action G N
  let := action F N
  intro a m
  apply (cancel_epi (z.hom.app (i.obj a) ⊵ₗ P.unmop.obj.toFunctor.obj (J.obj m))).mp
  rw [← Category.assoc,lineator_square F G H z i j p J x y h,Category.assoc,e]
  erw [← action_exchange_assoc,← action_exchange_assoc,← Category.assoc
    (z.hom.app (i.obj a) ⊵ₗ _),h,Category.assoc]
  rfl

end CatLib.ExtensionLift

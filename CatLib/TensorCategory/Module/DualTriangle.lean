/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 22:03:12 +08:00
-/
module

public import CatLib.TensorCategory.Module.RestrictionTriangle

/-! # Transport of dual tensor functors along a monoidal triangle -/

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

variable [RightRigidCategory B] (k : Type*) [Field k] [Abelian N] [Linear k N]

/-- Restrict endofunctors along H, using z to identify the two actions. -/
def triangleDual :
    letI := action G N
    letI := action F N
    DualModuleCategory D N k ⥤ DualModuleCategory B N k := by
  letI := action G N
  letI := action F N
  exact dualTensorFunctor k H N ⋙
    reversedFunctor (mapExact (triangle F G H z N) k)

local notation "R" => triangleDual F G H z N k

instance triangleDual_monoidal : (R).Monoidal := by
  let := action G N
  let := action F N
  unfold triangleDual
  infer_instance

theorem triangleDual_equivalence [H.IsEquivalence] : (R).IsEquivalence := by
  let := action G N
  let := action F N
  let L := comparisonEquivalence (triangle F G H z N) k
  let := action H N
  let := restrictionExact_isEquivalence H N N k
  let U := (restrictionExact H N N k).asEquivalence.trans L
  exact (inferInstance : (reversedEquivalence U).functor.IsEquivalence)

theorem triangleDual_lineator (P : DualModuleCategory E N k) (X : B) (n : N) :
    letI := action G N
    letI := action F N
    μₗ (((R).obj ((dualTensorFunctor k G N).obj P)).unmop.obj.toFunctor) X n =
      μₗ P.unmop.obj.toFunctor (F.obj X) n := by
  let := action G N
  let := action F N
  let := action H N
  let d := triangle F G H z N
  refine (change_map (S) (T) d.linear ((dualTensorFunctor k H N).obj
    ((dualTensorFunctor k G N).obj P)).unmop.obj X n).trans ?_
  let u := iso (S) (T) d.linear X (P.unmop.obj.toFunctor.obj n)
  apply (cancel_epi u.hom).mp
  erw [u.hom_inv_id_assoc]
  exact (μₗ_naturality_left P.unmop.obj.toFunctor (z.hom.app X) n).symm


def triangleDualIso :
    letI := action G N
    letI := action F N
    dualTensorFunctor k G N ⋙ (R) ≅ dualTensorFunctor k F N := by
  letI := action G N
  letI := action F N
  let U := dualTensorFunctor k G N ⋙ (R)
  let V := dualTensorFunctor k F N
  let u (P : DualModuleCategory E N k) : (U.obj P).unmop.obj ≅ (V.obj P).unmop.obj := by
    refine ModuleFunctor.isoMk (Iso.refl P.unmop.obj.toFunctor) ?_ ?_ <;>
      intro X n <;> change _ ≫ 𝟙 _ = X ⊴ₗ 𝟙 _ ≫ _ <;>
      rw [Category.comp_id,actionHomRight_id,Category.id_comp]
    · exact triangleDual_lineator F G H z N k P X n
    · exact (triangleDual_lineator F G H z N k P X n).symm
  refine NatIso.ofComponents (fun P => (ObjectProperty.isoMk _ (u P)).mop) ?_
  intro P Q f
  apply Quiver.Hom.unmop_inj
  apply ObjectProperty.hom_ext
  apply ModuleFunctor.Hom.ext
  change f.unmop.hom.hom ≫ 𝟙 _ = 𝟙 _ ≫ f.unmop.hom.hom
  simp

theorem triangleDualIso_monoidal :
    letI := action G N
    letI := action F N
    (triangleDualIso F G H z N k).hom.IsMonoidal := by
  let := action G N
  let := action F N
  constructor
  · apply Quiver.Hom.unmop_inj
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    ext n
    change ((𝟙 n ≫ 𝟙 _) ≫ 𝟙 _) ≫ 𝟙 _ = 𝟙 _
    simp
  · intro P Q
    apply Quiver.Hom.unmop_inj
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    ext n
    change ((𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _) ≫ 𝟙 _ =
      (P.unmop.obj.toFunctor.map (𝟙 _) ≫ 𝟙 _) ≫ 𝟙 _
    simp

end CatLib.RestrictAction

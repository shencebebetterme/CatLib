/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 22:56:03 +08:00
-/
module

public import CatLib.TensorCategory.Module.MarkedPullback

/-! # Monoidal comparison for two successive dual restrictions -/

@[expose] public section
noncomputable section
namespace CatLib.IdentityLineator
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
open RestrictAction
variable {B D N : Type*} [Category* B] [Category* D] [Category* N]
    [MonoidalCategory B] [MonoidalCategory D] [RightRigidCategory B]
    [s : MonoidalLeftAction B N] [MonoidalLeftAction D N]
    (H : B ⥤ D) [H.Monoidal]
    (z : @Functor.LeftLinear N N _ _ (𝟭 N) B _ _ s (action H N))
    (k : Type*) [Field k] [Abelian N] [Linear k N]

set_option quotPrecheck false
local notation "U" => iso s (action H N) z
local notation "d₀" => (show Comparison s from ⟨action H N,z⟩)

variable {A : Type*} [Category* A] [MonoidalCategory A] [RightRigidCategory A]
    [a : MonoidalLeftAction A N]
    (i : A ⥤ B) (j : A ⥤ D) [i.Monoidal] [j.Monoidal] (p : i ⋙ H ≅ j)
    (x : @Functor.LeftLinear N N _ _ (𝟭 N) A _ _ a (action i N))
    (y : @Functor.LeftLinear N N _ _ (𝟭 N) A _ _ a (action j N))
    (h : ∀ u n, (iso s (action H N) z (i.obj u) n).hom ≫ (iso a (action i N) x u n).hom =
      p.hom.app u ⊵ₗ n ≫ (iso a (action j N) y u n).hom)

local notation "L" => pull H z k ⋙ pull i x k
local notation "R" => pull j y k
include h in
theorem pull_square_map (P : DualModuleCategory D N k) (u : A) (n : N) :
    μₗ (((L).obj P).unmop.obj.toFunctor) u n = μₗ (((R).obj P).unmop.obj.toFunctor) u n := by
  let F := P.unmop.obj.toFunctor
  apply (cancel_epi (iso a (action i N) x u (F.obj n)).hom).mp
  apply (cancel_epi (U (i.obj u) (F.obj n)).hom).mp
  erw [pull_map i x k ((pull H z k).obj P),pull_map_assoc H z k P]
  change _ ≫ F.map _ ≫ F.map _ = _
  erw [← F.map_comp,h,F.map_comp,← μₗ_naturality_left_assoc,← Category.assoc (U _ _).hom,
    h,Category.assoc,pull_map j y k P]

def pull_square (e : ∀ u n, (U (i.obj u) n).hom ≫ (iso a (action i N) x u n).hom =
    p.hom.app u ⊵ₗ n ≫ (iso a (action j N) y u n).hom) : (L) ≅ (R) := by
  let U₁ := (L)
  let V := (R)
  let u (P : DualModuleCategory D N k) : (U₁.obj P).unmop.obj ≅ (V.obj P).unmop.obj := by
    refine ModuleFunctor.isoMk (Iso.refl P.unmop.obj.toFunctor) ?_ ?_ <;>
      intro X n <;> change _ ≫ 𝟙 _ = X ⊴ₗ 𝟙 _ ≫ _ <;>
      rw [Category.comp_id,actionHomRight_id,Category.id_comp]
    · exact pull_square_map H z k i j p x y e P X n
    · exact (pull_square_map H z k i j p x y e P X n).symm
  refine NatIso.ofComponents (fun P => (ObjectProperty.isoMk _ (u P)).mop) ?_
  intro P Q f
  apply Quiver.Hom.unmop_inj
  apply ObjectProperty.hom_ext
  apply ModuleFunctor.Hom.ext
  change f.unmop.hom.hom ≫ 𝟙 _ = 𝟙 _ ≫ f.unmop.hom.hom
  simp

theorem pull_square_monoidal :
    (pull_square H z k i j p x y h).hom.IsMonoidal := by
  constructor
  · apply Quiver.Hom.unmop_inj
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    ext n
    change ((𝟙 n ≫ 𝟙 _) ≫ (𝟙 _ ≫ 𝟙 _)) ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _
    simp
  · intro P Q
    apply Quiver.Hom.unmop_inj
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    ext n
    change ((𝟙 _ ≫ 𝟙 _) ≫ (𝟙 _ ≫ 𝟙 _)) ≫ 𝟙 _ =
      (P.unmop.obj.toFunctor.map (𝟙 _) ≫ 𝟙 _) ≫ (𝟙 _ ≫ 𝟙 _)
    simp


end CatLib.IdentityLineator

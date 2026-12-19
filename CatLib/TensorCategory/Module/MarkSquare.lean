/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 23:04:46 +08:00
-/
module

public import CatLib.TensorCategory.Module.TransportMark

/-! # Changing the endpoints of a marked module functor -/

@[expose] public section
noncomputable section
namespace CatLib.MarkedTriangle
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
open IdentityLineator RestrictAction
variable {D E A B M N : Type*} [Category* A] [Category* B] [Category* D] [Category* E]
    [MonoidalCategory A] [MonoidalCategory B] [MonoidalCategory D] [MonoidalCategory E]
    [RightRigidCategory D] [Category* N] [MonoidalLeftAction B N]
    [Category* M] [MonoidalLeftAction A M]
    (a : D ⥤ A) (b : E ⥤ B) (i : D ⥤ E) (L : A ⥤ B)
    [a.Monoidal] [b.Monoidal] [i.Monoidal] [L.Monoidal]
    (e : i ⋙ b ≅ a ⋙ L) [e.hom.IsMonoidal]
    (J : M ⥤ N) (x : letI := action L N; J.LeftLinear A)

set_option quotPrecheck false
local notation "S" => action a M
local notation "T" => action (a ⋙ L) N
local notation "U" => (letI := action L N; action a N)
local notation "V" => (letI := action b N; action i N)

include x e in
/-- Change both ends of a module functor by a monoidal square. -/
theorem square :
    ∃ l : @Functor.LeftLinear M N _ _ J D _ _ (S) (V), ∀ d m,
      (@μₗIso M N _ _ J D _ _ (S) (V) l d m).hom =
        e.hom.app d ⊵ₗ J.obj m ≫
          (letI := action L N; letI := x; μₗ J (a.obj d) m) := by
  let := action L N
  let P : ModuleFunctor A M N := { toFunctor := J, linear := x }
  let := action a M
  let : (Iso.refl (a ⋙ L)).hom.IsMonoidal := inferInstanceAs (NatTrans.IsMonoidal (𝟙 (a ⋙ L)))
  let t := RestrictAction.triangle (a ⋙ L) L a (Iso.refl _) N
  let R := backward (T) (U) t.linear
  let F := @ModuleFunctor.comp D _ _ M N _ _ (S) (U) N _ (T) (restrict a P) R
  let y : @Functor.LeftLinear M N _ _ J D _ _ (S) (T) :=
    @ModuleFunctor.linear D _ _ M N _ _ (S) (T) F
  obtain ⟨l,h⟩ := mark b i (a ⋙ L) e J y
  refine ⟨l,?_⟩
  intro d m
  rw [h]
  let u := iso (T) (U) t.linear d (J.obj m)
  have hu : u.hom = 𝟙 (L.obj (a.obj d) ⊙ₗ J.obj m) := id_actionHomLeft _ _
  have hv : u.inv = 𝟙 (L.obj (a.obj d) ⊙ₗ J.obj m) := by
    have w := u.hom_inv_id
    erw [hu,Category.id_comp] at w
    exact w
  change e.hom.app d ⊵ₗ J.obj m ≫
    (@μₗ N N _ _ (𝟭 N) D _ _ (U) (T)
      (@Functor.LeftLinear.toLaxLeftLinear N N _ _ _ D _ _ (U) (T)
        (@ModuleFunctor.linear D _ _ N N _ _ (U) (T) R)) d (J.obj m)) ≫ _ = _
  erw [backward_map,hv,Category.id_comp]
  rfl

end CatLib.MarkedTriangle

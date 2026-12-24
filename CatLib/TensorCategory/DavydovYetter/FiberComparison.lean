/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 06:21:58 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.CoregularInclusion

/-! # The unit inclusion under the central bar comparison
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.Bar
open CategoryTheory Category Limits MonoidalCategory
open CatLib.DavydovYetter.Multilinear
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v
variable {C : Type u} {D : Type*} [Category.{v} C] [Category.{v} D] [MonoidalCategory D]
  {F : C ⥤ D}
variable [MonoidalCategory C] [F.Monoidal] [RigidCategory C] {R : D ⥤ C}
  (a : F ⊣ R)
local notation "J" => 𝟙_ (RelativeCenter F)
local notation "I" => 𝟙_ (RelativeCenter (𝟭 C))
local notation "S" => centralPush F
local notation "V" => coregular a
variable (k : Type*) [CommRing k] [Preadditive C] [MonoidalPreadditive C]
  [Linear k C] [MonoidalLinear k C] (q : HopfDouble.Relative (𝟭 C))
  [RightRigidCategory D] [Preadditive D] [MonoidalPreadditive D]
  [Linear k D] [MonoidalLinear k D] [F.Additive] [F.Linear k] (p : HopfDouble.Relative F)
local notation "u₀" => pushUnit F
local notation "E" => interchange p q a
local notation "X" => CategoryTheory.Functor.obj (S) (I)
local notation "G" => CatLib.Bar.power (Comonad.toFunctor (comonad p))
variable (n : ℕ)

/-- Moving the right adjoint past the complex and taking the coefficient
map to the coregular object gives the ordinary change of functor on bar terms. -/
theorem adjunctionIso_coregular (f : source q n I ⟶ I) :
    (adjunctionIso k a p q (I) (J)).hom.f n (comparison k q n (I) (V) (f ≫ coregularUnit a)) =
      comparison k p n (X) (J) (((E).iterate (n+1) (I)).hom ≫ (S).map f ≫ (u₀).hom) := by
  change comparison k p n (X) (J) ((E).adjoint k (pushAdjunction a) (I) (J) n
    ((comparison k q n (I) (V)).symm (comparison k q n (I) (V) (f ≫ coregularUnit a)))) = _
  rw [LinearEquiv.symm_apply_apply, CatLib.Bar.Interchange.adjoint_apply,
    CategoryTheory.Functor.map_comp, assoc]
  have h : (S).map (coregularUnit a) ≫ (pushAdjunction a).counit.app (J) = (u₀).hom := by
    erw [← (pushAdjunction a).homEquiv_counit]
    exact ((pushAdjunction a).homEquiv _ _).symm_apply_apply _
  rw [h]

theorem fiberInclusion_comparison (f : source q n I ⟶ I) :
    (fiberInclusion a k q p).f n (comparison k q n (I) (I) f) =
      comparison k p n (J) (J) ((G (n+1)).map (u₀).inv ≫
        ((E).iterate (n+1) (I)).hom ≫ (S).map f ≫ (u₀).hom) := by
  let b : (Opposite.op (X), J) ⟶ (Opposite.op (J), J) := ((u₀).inv.op, 𝟙 _)
  change ((complexFunctor k p).map b).f n ((adjunctionIso k a p q (I) (J)).hom.f n
    ((coregularInclusion a k q).f n (comparison k q n (I) (I) f))) = _
  rw [coregularInclusion_comparison, adjunctionIso_coregular, complexFunctor_map]
  change comparison k p n (J) (J) ((G (n+1)).map (u₀).inv ≫
    (comparison k p n (X) (J)).symm (comparison k p n (X) (J) _) ≫ 𝟙 _) = _
  rw [LinearEquiv.symm_apply_apply, comp_id]

end CatLib.DavydovYetter.Bar

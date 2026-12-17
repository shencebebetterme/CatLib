/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:33:04 +08:00
-/
module

public import CatLib.TensorCategory.Reconstruction.Quasi.Uniqueness
public import CatLib.TensorCategory.Reconstruction.Quasi.TwistNormalization

/-! # Uniqueness up to a normalized twist (EGNO 5.12.8) -/

@[expose] public section
namespace CatLib.QuasiFiberStructure
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false

universe w
variable {k : Type w} [Field k] {C : Type*} [Category* C] [MonoidalCategory C]
    [Abelian C] [Linear k C] {F G : C ⥤ ModuleCat.{w} k}
    (J : QuasiFiberStructure k F) (K : QuasiFiberStructure k G)

theorem pullback_unit (e : F ≅ G) :
    (J.pullback K e).unitIso.hom ≫ e.hom.app (𝟙_ C) = K.unitIso.hom := by
  simp [pullback]

@[reassoc]
theorem pullback_tensor (e : F ≅ G) (X Y : C) :
    (J.pullback K e).tensorIso.hom.app (X, Y) ≫ e.hom.app (X ⊗ Y) =
      (e.hom.app X ⊗ₘ e.hom.app Y) ≫ K.tensorIso.hom.app (X, Y) := by
  change ((e.hom.app X ⊗ₘ e.hom.app Y) ≫ K.tensorIso.hom.app (X, Y) ≫ e.inv.app (X ⊗ Y)) ≫
    e.hom.app (X ⊗ Y) = _
  simp

/-- Normalization is invariant under transport of both the tensor and unit maps. -/
theorem pullback_isNormalized (e : F ≅ G) (hK : K.IsNormalized) :
    (J.pullback K e).IsNormalized := by
  constructor
  · intro X
    apply (cancel_mono (e.hom.app X)).mp
    erw [Category.assoc, Category.assoc, e.hom.naturality, pullback_tensor_assoc,
      whiskerRight_comp_tensorHom_assoc, pullback_unit, tensorHom_def', Category.assoc,
      hK.1 X, leftUnitor_naturality]
  · intro X
    apply (cancel_mono (e.hom.app X)).mp
    erw [Category.assoc, Category.assoc, e.hom.naturality, pullback_tensor_assoc,
      whiskerLeft_comp_tensorHom_assoc, pullback_unit, tensorHom_def, Category.assoc,
      hK.2 X, rightUnitor_naturality]

/-- For normalized quasi-fiber functors the isomorphism in EGNO 5.12.8
can be chosen so that the twist is trivial in both unit slots. -/
theorem unique_up_to_normalized_twist [MonoidalPreadditive C] [RingCategory k C]
    [RightRigidCategory C] [FiniteAbelianCategory k C]
    (hJ : J.IsNormalized) (hK : K.IsNormalized) :
    ∃ (e : F ≅ G) (β : F.prod F ⋙ tensor (ModuleCat k) ≅ F.prod F ⋙ tensor (ModuleCat k)),
      J.unitIso.hom ≫ e.hom.app (𝟙_ C) = K.unitIso.hom ∧
      (∀ X, β.hom.app (𝟙_ C, X) = 𝟙 (F.obj (𝟙_ C) ⊗ F.obj X)) ∧
      (∀ X, β.hom.app (X, 𝟙_ C) = 𝟙 (F.obj X ⊗ F.obj (𝟙_ C))) ∧
      ∀ X Y : C, β.hom.app (X, Y) ≫ J.tensorIso.hom.app (X, Y) ≫ e.hom.app (X ⊗ Y) =
        (e.hom.app X ⊗ₘ e.hom.app Y) ≫ K.tensorIso.hom.app (X, Y) := by
  obtain ⟨i⟩ := J.nonempty_iso K
  let e := J.matchUnit K i
  have hu : J.unitIso = (J.pullback K e).unitIso := by
    apply Iso.ext
    apply (cancel_mono (e.hom.app (𝟙_ C))).mp
    exact (J.matchUnit_unit K i).trans (J.pullback_unit K e).symm
  have h := J.pullback_isNormalized K e hK
  exact ⟨e, J.comparisonTwist K e, J.matchUnit_unit K i, twist_app_unit_left hJ h hu,
    twist_app_unit_right hJ h hu, J.comparisonTwist_tensor K e⟩

end CatLib.QuasiFiberStructure

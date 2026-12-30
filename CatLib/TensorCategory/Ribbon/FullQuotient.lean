/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 22:34:34 +08:00
-/
module

public import CatLib.TensorCategory.Ribbon.FullSubcategory
public import CatLib.TensorCategory.Ribbon.Quotient

/-! # Full ribbon subcategories and negligible morphisms

A return morphism between objects of a full subcategory already lies
in the subcategory. Thus the ambient trace pairing induces exactly
the same congruence, even if neither category is abelian.
-/

@[expose] public section
noncomputable section
namespace CatLib.FullRibbonSubcategory
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
variable (k : Type*) [Field k] {C : Type*} [Category* C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C]
  (P : ObjectProperty C) [P.IsMonoidal] (hd : ∀ {X}, P X → P (ᘁX) ∧ P Xᘁ)
  (r : RibbonStructure C)

local notation "T" => r.toBraidingTwist.toPivotal.cyclicTrace k
local notation "s" => ribbon P hd r
abbrev restrictedTrace :=
  letI := rigid P hd
  (ribbon P hd r).toBraidingTwist.toPivotal.cyclicTrace k
local notation "U" => restrictedTrace k P hd r

/-- The kernel of the restricted projection consists exactly of the
pairs identified by the trace quotient of the full subcategory. -/
theorem relation_iff {X Y : P.FullSubcategory} (f g : X ⟶ Y) :
    (U).relation f g ↔ (T).relation f.hom g.hom := by
  refine ⟨fun e h => ?_, fun e h => ?_⟩
  · exact congrArg P.ι.map (e (P.homMk h))
  · exact P.ι.map_injective (e h.hom)

/-- Inclusion induces a fully faithful functor on trace quotients. -/
def quotientInclusion : (U).Quot ⥤ (T).Quot :=
  CategoryTheory.Quotient.lift _ (P.ι ⋙ (T).project) fun _ _ f g e =>
    (CategoryTheory.Quotient.functor_map_eq_iff _ _ _).mpr ((relation_iff k P hd r f g).mp e)

local notation "F" => quotientInclusion k P hd r

instance quotientInclusion_full : (F).Full where
  map_surjective := by
    rintro ⟨X⟩ ⟨Y⟩ f
    obtain ⟨g,rfl⟩ := (T).project.map_surjective (X := X.obj) (Y := Y.obj) f
    exact ⟨(U).project.map (P.homMk g),rfl⟩

instance quotientInclusion_faithful : (F).Faithful where
  map_injective := by
    rintro ⟨X⟩ ⟨Y⟩ ⟨f⟩ ⟨g⟩ e
    exact (CategoryTheory.Quotient.functor_map_eq_iff _ _ _).mpr
      ((relation_iff k P hd r f g).mpr ((CategoryTheory.Quotient.functor_map_eq_iff _ _ _).mp e))

instance quotientInclusion_additive : (F).Additive where
  map_add := by rintro _ _ ⟨_⟩ ⟨_⟩; rfl

instance quotientInclusion_linear : (F).Linear k where
  map_smul := by rintro _ _ ⟨_⟩ _; rfl

instance quotientInclusion_monoidal : (F).Monoidal := Functor.CoreMonoidal.toMonoidal {
  εIso := Iso.refl _
  μIso _ _ := Iso.refl _
  μIso_hom_natural_left := by
    rintro _ _ ⟨_⟩ _
    simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
    rfl
  μIso_hom_natural_right := by
    rintro _ _ _ ⟨_⟩
    simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
    rfl
  associativity := by intros; simp; rfl
  left_unitality := by intros; simp; rfl
  right_unitality := by intros; simp; rfl }

instance quotientInclusion_braided : (F).Braided where
  braided X Y := by
    change 𝟙 _ ≫ (F).map (β_ X Y).hom = (F).map (β_ X Y).hom ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]

theorem quotientInclusion_twist (X : (U).Quot) :
    letI := rigid P hd
    (F).map (((s).ribbonQuotient k).ribbon.θ.hom.app X) =
      (r.ribbonQuotient k).ribbon.θ.hom.app ((F).obj X) := rfl

end CatLib.FullRibbonSubcategory

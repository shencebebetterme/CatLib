/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 14:37:22 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Polyad.Center.Actions
public import CatLib.CategoryTheory.Monoidal.RelativeCenterSupported

/-! # The neutral algebra category is the relative center -/

@[expose] public section
noncomputable section
namespace CatLib.GradedCentralizer
open CategoryTheory MonoidalCategory Category HopfDouble
set_option backward.isDefEq.respectTransparency false
variable {G C : Type*} [Group G] [Category* C] [MonoidalCategory C]
    (S : GradedCentralizer G C) {g h k l m n : G} {A B E X Y Z : C}
instance neutralMonoidal : (S.P 1).IsMonoidal where
  prop_unit := S.one
  prop_tensor _ _ a b := S.prod (one_mul 1) a b

variable [RightRigidCategory C]

abbrev neutral := S.polyad.Fiber (SingleObj.star G)
abbrev relative := RelativeCenter (S.P 1).ι

def neutralAction (M : S.relative) : S.obj 1 M.1 ⟶ M.1 :=
  S.desc (fun A a => (M.2.β ⟨A,a⟩).hom) (fun A B a b f =>
    M.2.naturality ((S.P 1).homMk (X := ⟨A,a⟩) (Y := ⟨B,b⟩) f))

omit [RightRigidCategory C] in
theorem neutral_beta (M : S.relative) (a : S.P 1 A) :
    S.beta a (S.neutralAction M) = (M.2.β ⟨A,a⟩).hom := S.fac ..

theorem neutral_mul (M : S.relative) :
    (S.functor 1).map (S.neutralAction M) ≫ S.neutralAction M =
      S.mul (one_mul 1) M.1 ≫ S.neutralAction M := by
  apply (S.action_mul ..).mpr
  intro A B a b
  rw [S.neutral_beta,S.neutral_beta,S.neutral_beta]
  exact RelativeCenter.inclusion_hexagon M ⟨A,a⟩ ⟨B,b⟩

def fromRelative : S.relative ⥤ S.neutral where
  obj M :=
    { A := M.1
      a := S.neutralAction M
      unit := S.unit_of_mul _ (S.neutral_mul M) (by rw [S.neutral_beta]; infer_instance)
      assoc := (S.neutral_mul M).symm }
  map {M N} f := ⟨f.f,by
    apply (S.action_map (S.neutralAction M) (S.neutralAction N) f.f).mpr
    intro A a
    rw [S.neutral_beta,S.neutral_beta]
    exact f.comm ⟨A,a⟩⟩
  map_id _ := rfl
  map_comp _ _ := rfl

instance : S.fromRelative.Faithful where
  map_injective e := RelativeCenter.Hom.ext (congrArg Monad.Algebra.Hom.f e)

instance : S.fromRelative.Full where
  map_surjective {M N} f := by
    refine ⟨⟨f.f,?_⟩,rfl⟩
    intro A
    have e := (S.action_map (S.neutralAction M) (S.neutralAction N) f.f).mp f.h A.property
    rw [S.neutral_beta,S.neutral_beta] at e
    exact e

def neutralUnit : 𝟙_ S.neutral ≅ S.fromRelative.obj (𝟙_ S.relative) :=
  Monad.Algebra.isoMk (Iso.refl (𝟙_ C)) (by
    change (S.functor 1).map (𝟙 (𝟙_ C)) ≫ S.neutralAction (𝟙_ S.relative) = S.counit 1 ≫ 𝟙 _
    erw [CategoryTheory.Functor.map_id,id_comp,comp_id]
    apply S.ext
    intro A a
    exact (S.neutral_beta (𝟙_ S.relative) a).trans (S.part_counit a).symm)

def neutralTensor (X Y : S.relative) :
    S.fromRelative.obj X ⊗ S.fromRelative.obj Y ≅ S.fromRelative.obj (X ⊗ Y) :=
  Monad.Algebra.isoMk (Iso.refl (X.1 ⊗ Y.1)) (by
    change (S.functor 1).map (𝟙 _) ≫ S.neutralAction (X ⊗ Y) =
      (S.split 1 X.1 Y.1 ≫ (S.neutralAction X ⊗ₘ S.neutralAction Y)) ≫ 𝟙 _
    erw [CategoryTheory.Functor.map_id,id_comp,comp_id]
    apply S.ext
    intro A a
    change S.beta a (S.neutralAction (X ⊗ Y)) =
      S.beta a (S.split 1 X.1 Y.1 ≫ (S.neutralAction X ⊗ₘ S.neutralAction Y))
    rw [S.neutral_beta,S.beta_tensor,S.neutral_beta,S.neutral_beta]
    rfl)

def relativeCore : S.fromRelative.CoreMonoidal where
  εIso := S.neutralUnit
  μIso := S.neutralTensor
  μIso_hom_natural_left f Z := Monad.Algebra.Hom.ext
    ((Category.comp_id (f.f ▷ Z.1)).trans (Category.id_comp _).symm)
  μIso_hom_natural_right Z f := Monad.Algebra.Hom.ext
    ((Category.comp_id (Z.1 ◁ f.f)).trans (Category.id_comp _).symm)
  associativity X Y Z := by
    apply Monad.Algebra.Hom.ext
    change 𝟙 _ ▷ _ ≫ 𝟙 _ ≫ (α_ X.1 Y.1 Z.1).hom =
      (α_ _ _ _).hom ≫ _ ◁ 𝟙 _ ≫ 𝟙 _
    simp
  left_unitality X := by
    apply Monad.Algebra.Hom.ext
    change (λ_ X.1).hom = 𝟙 _ ▷ _ ≫ 𝟙 _ ≫ (λ_ _).hom
    simp
  right_unitality X := by
    apply Monad.Algebra.Hom.ext
    change (ρ_ X.1).hom = _ ◁ 𝟙 _ ≫ 𝟙 _ ≫ (ρ_ _).hom
    simp

instance fromRelativeMonoidal : S.fromRelative.Monoidal := S.relativeCore.toMonoidal

variable [LeftRigidCategory C] [S.DualClosed]

omit [LeftRigidCategory C] [S.DualClosed] in
theorem neutral_hex (M : S.neutral) (a : S.P 1 A) (b : S.P 1 B) :
    S.beta (S.prod (one_mul 1) a b) M.a = seq (S.beta a M.a) (S.beta b M.a) :=
  (S.action_mul (one_mul 1) M.a M.a M.a).mp M.assoc.symm a b

instance neutral_iso (M : S.neutral) (a : S.P 1 A) : IsIso (S.beta a M.a) := by
  have b : S.P 1 (ᘁA) := by simpa using DualClosed.left (S := S) a
  have o : S.beta S.one M.a = empty M.A := by
    have u : S.unit M.A ≫ M.a = 𝟙 _ := M.unit
    rw [S.beta_one,u,whiskerLeft_id,comp_id]
  apply iso_of_dual _ (S.beta b M.a)
  · rw [← S.neutral_hex M a b,← S.beta_nat _ S.one,o]
  · rw [← S.neutral_hex M b a,S.beta_nat S.one,o]

def relativeObj (M : S.neutral) : S.relative :=
  ⟨M.A, {
    β A := asIso (S.beta A.property M.a)
    naturality {A B} f := S.beta_nat A.property B.property M.a f.hom
    monoidal A B := by
      change M.A ◁ 𝟙 _ ≫ S.beta (S.prod (one_mul 1) A.property B.property) M.a =
        _ ≫ _ ≫ _ ≫ _ ≫ _ ≫ 𝟙 _ ▷ M.A
      rw [whiskerLeft_id,id_comp,id_whiskerRight,comp_id,S.neutral_hex]
      rfl }⟩

instance : S.fromRelative.EssSurj where
  mem_essImage M := by
    refine ⟨S.relativeObj M,⟨Monad.Algebra.isoMk (Iso.refl M.A) ?_⟩⟩
    change (S.functor 1).map (𝟙 M.A) ≫ M.a = S.neutralAction (S.relativeObj M) ≫ 𝟙 _
    rw [CategoryTheory.Functor.map_id,id_comp,comp_id]
    apply S.ext
    intro A a
    exact (S.neutral_beta (S.relativeObj M) a).symm

instance : S.fromRelative.IsEquivalence where

def relativeEquivalence : S.relative ≌ S.neutral := S.fromRelative.asEquivalence

end CatLib.GradedCentralizer

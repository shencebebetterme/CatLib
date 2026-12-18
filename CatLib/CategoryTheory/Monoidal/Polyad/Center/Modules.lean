/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 14:39:47 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Polyad.Center.Density
public import CatLib.CategoryTheory.Monoidal.Polyad.Tensor
public import Mathlib.CategoryTheory.Monoidal.Center

/-! # The center as the category of centralizer modules -/

@[expose] public section
noncomputable section
namespace CatLib.GradedCentralizer
open CategoryTheory MonoidalCategory Category HopfDouble
set_option backward.isDefEq.respectTransparency false
variable {G C : Type*} [Group G] [Category* C] [MonoidalCategory C]
    (S : GradedCentralizer G C) {g h k l m n : G} {A B E X Y Z : C}
def centerAction (M : Center C) (g : G) : S.obj g M.1 ⟶ M.1 :=
  S.desc (fun A _ => (M.2.β A).hom) (fun _ _ _ _ f => M.2.naturality f)

theorem center_beta (M : Center C) (a : S.P g A) :
    S.beta a (S.centerAction M g) = (M.2.β A).hom := S.fac ..

variable [RightRigidCategory C]

theorem center_mul (M : Center C) (p : g * h = k) :
    (S.functor g).map (S.centerAction M h) ≫ S.centerAction M g =
      S.mul p M.1 ≫ S.centerAction M k := by
  apply (S.action_mul ..).mpr
  intro A B a b
  rw [S.center_beta,S.center_beta,S.center_beta]
  exact M.2.monoidal A B

def moduleObj (M : Center C) : S.polyad.Module where
  obj _ := M.1
  act g := S.centerAction M g
  unit _ := S.unit_of_mul (S.centerAction M 1) (S.center_mul M (one_mul 1)) (by rw [S.center_beta]; infer_instance)
  mul _ _ _ p := S.center_mul M p

def fromCenter : Center C ⥤ S.polyad.Module where
  obj := S.moduleObj
  map {M N} f := ⟨fun _ => f.f,by
    intro i j g
    apply (S.action_map (S.centerAction M g) (S.centerAction N g) f.f).mpr
    intro A a
    rw [S.center_beta,S.center_beta]
    exact f.comm A⟩
  map_id _ := rfl
  map_comp _ _ := rfl

instance : S.fromCenter.Faithful where
  map_injective e := Center.ext _ _ (congrArg (fun f => f.f (SingleObj.star G)) e)

def centerUnit : 𝟙_ S.polyad.Module ≅ S.fromCenter.obj (𝟙_ (Center C)) :=
  Polyad.moduleIso (fun _ => Iso.refl (𝟙_ C)) (by
    intro i j g
    change (S.functor g).map (𝟙 (𝟙_ C)) ≫ S.centerAction (𝟙_ (Center C)) g = S.counit g ≫ 𝟙 _
    erw [CategoryTheory.Functor.map_id,id_comp,comp_id]
    apply S.ext
    intro A a
    exact (S.center_beta (𝟙_ (Center C)) a).trans (S.part_counit a).symm)

def centerTensor (X Y : Center C) :
    S.fromCenter.obj X ⊗ S.fromCenter.obj Y ≅ S.fromCenter.obj (X ⊗ Y) :=
  Polyad.moduleIso (fun _ => Iso.refl (X.1 ⊗ Y.1)) (by
    intro i j g
    change (S.functor g).map (𝟙 _) ≫ S.centerAction (X ⊗ Y) g =
      (S.split g X.1 Y.1 ≫ (S.centerAction X g ⊗ₘ S.centerAction Y g)) ≫ 𝟙 _
    erw [CategoryTheory.Functor.map_id,id_comp,comp_id]
    apply S.ext
    intro A a
    change S.beta a (S.centerAction (X ⊗ Y) g) =
      S.beta a (S.split g X.1 Y.1 ≫ (S.centerAction X g ⊗ₘ S.centerAction Y g))
    rw [S.center_beta,S.beta_tensor,S.center_beta,S.center_beta]
    rfl)

def centerCore : S.fromCenter.CoreMonoidal where
  εIso := S.centerUnit
  μIso := S.centerTensor
  μIso_hom_natural_left f Z := Polyad.Module.Hom.ext
    (funext fun _ => (Category.comp_id (f.f ▷ Z.1)).trans (Category.id_comp _).symm)
  μIso_hom_natural_right Z f := Polyad.Module.Hom.ext
    (funext fun _ => (Category.comp_id (Z.1 ◁ f.f)).trans (Category.id_comp _).symm)
  associativity X Y Z := by
    apply Polyad.Module.Hom.ext
    funext i
    change 𝟙 _ ▷ _ ≫ 𝟙 _ ≫ (α_ X.1 Y.1 Z.1).hom =
      (α_ _ _ _).hom ≫ _ ◁ 𝟙 _ ≫ 𝟙 _
    simp
  left_unitality X := by
    apply Polyad.Module.Hom.ext
    funext i
    change (λ_ X.1).hom = 𝟙 _ ▷ _ ≫ 𝟙 _ ≫ (λ_ _).hom
    simp
  right_unitality X := by
    apply Polyad.Module.Hom.ext
    funext i
    change (ρ_ X.1).hom = _ ◁ 𝟙 _ ≫ 𝟙 _ ≫ (ρ_ _).hom
    simp

instance fromCenterMonoidal : S.fromCenter.Monoidal := S.centerCore.toMonoidal

variable [Preadditive C] [MonoidalPreadditive C] [S.Decomposes]

instance : S.fromCenter.Full where
  map_surjective {M N} f := by
    let d : M.1 ⟶ N.1 := f.f (SingleObj.star G)
    refine ⟨⟨d,?_⟩,rfl⟩
    intro A
    apply S.test_ext (tensorLeft M.1) (X := A)
    intro g B b s
    have e := (S.action_map (S.centerAction M g) (S.centerAction N g) d).mp
      (f.comm (i := SingleObj.star G) (j := SingleObj.star G) g) b
    rw [S.center_beta,S.center_beta] at e
    change M.1 ◁ s ≫ d ▷ A ≫ _ = M.1 ◁ s ≫ _ ≫ _
    rw [whisker_exchange_assoc,N.2.naturality,← assoc,e,assoc,← assoc (M.1 ◁ s),
      M.2.naturality,assoc,whisker_exchange]

abbrev underlying (M : S.polyad.Module) : C := M.obj (SingleObj.star G)

def action (M : S.polyad.Module) (g : G) : S.obj g (S.underlying M) ⟶ S.underlying M :=
  M.act (i := SingleObj.star G) (j := SingleObj.star G) g

theorem ext_one (M : S.polyad.Module) :
    S.extend (S.action M) (𝟙_ C) = empty (S.underlying M) := by
  have e : S.unit (S.underlying M) ≫ S.action M 1 = 𝟙 _ := M.unit (SingleObj.star G)
  rw [S.extend_beta _ S.one,S.beta_one,e,whiskerLeft_id,comp_id]

theorem ext_tensor (M : S.polyad.Module) (A B : C) :
    S.extend (S.action M) (A ⊗ B) =
      seq (S.extend (S.action M) A) (S.extend (S.action M) B) :=
  S.extend_tensor _ (fun g h k p _ _ a b =>
    (S.action_mul p _ _ _).mp
      (M.mul (i := SingleObj.star G) (j := SingleObj.star G) (k := SingleObj.star G)
        g h (c := k) p) a b) _ _

variable [LeftRigidCategory C]

instance ext_iso (M : S.polyad.Module) (A : C) : IsIso (S.extend (S.action M) A) := by
  apply iso_of_dual _ (S.extend (S.action M) (ᘁA))
  · rw [← S.ext_tensor,← S.extend_nat,S.ext_one]
  · rw [← S.ext_tensor,S.extend_nat,S.ext_one]

def centerObj (M : S.polyad.Module) : Center C :=
  ⟨S.underlying M, {
    β A := asIso (S.extend (S.action M) A)
    naturality f := S.extend_nat _ f
    monoidal A B := S.ext_tensor M A B }⟩

instance : S.fromCenter.EssSurj where
  mem_essImage M := by
    refine ⟨S.centerObj M,⟨Polyad.moduleIso (fun _ => Iso.refl (S.underlying M)) ?_⟩⟩
    intro i j g
    change (S.functor g).map (𝟙 _) ≫ S.action M g = S.centerAction (S.centerObj M) g ≫ 𝟙 _
    erw [CategoryTheory.Functor.map_id,id_comp,comp_id]
    apply S.ext
    intro A a
    exact (S.extend_beta (S.action M) a).symm.trans (S.center_beta (S.centerObj M) a).symm

instance : S.fromCenter.IsEquivalence where

def centerEquivalence : Center C ≌ S.polyad.Module := S.fromCenter.asEquivalence

end CatLib.GradedCentralizer

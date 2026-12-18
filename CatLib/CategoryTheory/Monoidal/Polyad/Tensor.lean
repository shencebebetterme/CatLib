/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 14:21:18 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Polyad.Oplax

/-! # Tensor products of polyad modules and the monoidal lifting equivalence -/

@[expose] public section
noncomputable section
namespace CatLib.Polyad
open CategoryTheory Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
universe u v w r
variable {D : Type u} [Category.{v} D] {C : D → Type w} [∀ i, Category.{r} (C i)]
    (T : Polyad C) {i j k l : D}
open Functor.OplaxMonoidal
variable [∀ i, MonoidalCategory (C i)] [T.Comonoidal]
namespace Module
open Comonoidal

def one : T.Module where
  obj i := 𝟙_ (C i)
  act a := η (T.F a)
  unit := unit_one (T := T)
  mul a b _ p := (mul_one (T := T) a b p).symm

variable {T}

def tensor (X Y : T.Module) : T.Module where
  obj i := X.obj i ⊗ Y.obj i
  act {i j} a := δ (T.F a) (X.obj j) (Y.obj j) ≫ (X.act a ⊗ₘ Y.act a)
  unit i := by
    rw [unit_tensor_assoc,tensorHom_comp_tensorHom,X.unit,Y.unit]
    exact id_tensorHom_id (X.obj i) (Y.obj i)
  mul a b c p := by
    rw [mul_tensor_assoc,tensorHom_comp_tensorHom,Functor.map_comp,Category.assoc,
      ← δ_natural_assoc,tensorHom_comp_tensorHom,X.mul a b p,Y.mul a b p]

def tensorMap {X Y Z W : T.Module} (f : X ⟶ Y) (g : Z ⟶ W) :
    tensor X Z ⟶ tensor Y W where
  f i := f.f i ⊗ₘ g.f i
  comm a := by
    dsimp only [tensor]
    rw [← δ_natural_assoc,Category.assoc,tensorHom_comp_tensorHom,
      tensorHom_comp_tensorHom,f.comm,g.comm]

def assocIso (X Y Z : T.Module) : tensor (tensor X Y) Z ≅ tensor X (tensor Y Z) :=
  moduleIso (fun i => α_ (X.obj i) (Y.obj i) (Z.obj i)) (by
    intro i j a
    dsimp only [tensor]
    have e {A B U V W : C i} (f : A ⟶ B) (g : B ⟶ U) (h : V ⟶ W) :
        (f ≫ g) ⊗ₘ h = f ▷ V ≫ (g ⊗ₘ h) := by simp [tensorHom_def]
    have d {A B U V W : C i} (f : A ⟶ B) (g : B ⟶ U) (h : V ⟶ W) :
        h ⊗ₘ (f ≫ g) = V ◁ f ≫ (h ⊗ₘ g) := by simp [tensorHom_def']
    rw [d,e,Category.assoc,Category.assoc,associator_naturality,associativity_assoc])

def leftIso (X : T.Module) : tensor (one T) X ≅ X :=
  moduleIso (fun i => λ_ (X.obj i)) (by
    intro i j a
    dsimp only [tensor,one]
    rw [tensorHom_def,Category.assoc,Category.assoc,leftUnitor_naturality,left_unitality_hom_assoc])

def rightIso (X : T.Module) : tensor X (one T) ≅ X :=
  moduleIso (fun i => ρ_ (X.obj i)) (by
    intro i j a
    dsimp only [tensor,one]
    rw [tensorHom_def',Category.assoc,Category.assoc,rightUnitor_naturality,right_unitality_hom_assoc])

instance monoidal : MonoidalCategory T.Module where
  tensorObj := tensor
  tensorHom := tensorMap
  whiskerLeft X _ _ f := ⟨fun i => X.obj i ◁ f.f i, by
    intro i j a
    have e := (tensorMap (𝟙 X) f).comm a
    simpa only [tensorMap,id_f,id_tensorHom] using e⟩
  whiskerRight f X := ⟨fun i => f.f i ▷ X.obj i, by
    intro i j a
    have e := (tensorMap f (𝟙 X)).comm a
    simpa only [tensorMap,id_f,tensorHom_id] using e⟩
  tensorUnit := one T
  associator := assocIso
  leftUnitor := leftIso
  rightUnitor := rightIso
  tensorHom_def f g :=
    Hom.ext (funext fun i => MonoidalCategory.tensorHom_def (f.f i) (g.f i))
  id_tensorHom_id X Y :=
    Hom.ext (funext fun i => MonoidalCategory.id_tensorHom_id (X.obj i) (Y.obj i))
  tensorHom_comp_tensorHom f g h l :=
    Hom.ext (funext fun i => MonoidalCategory.tensorHom_comp_tensorHom (f.f i) (g.f i) (h.f i) (l.f i))
  whiskerLeft_id X Y :=
    Hom.ext (funext fun i => MonoidalCategory.whiskerLeft_id (X.obj i) (Y.obj i))
  id_whiskerRight X Y :=
    Hom.ext (funext fun i => MonoidalCategory.id_whiskerRight (X.obj i) (Y.obj i))
  associator_naturality f g h :=
    Hom.ext (funext fun i => MonoidalCategory.associator_naturality (f.f i) (g.f i) (h.f i))
  leftUnitor_naturality f :=
    Hom.ext (funext fun i => MonoidalCategory.leftUnitor_naturality (f.f i))
  rightUnitor_naturality f :=
    Hom.ext (funext fun i => MonoidalCategory.rightUnitor_naturality (f.f i))
  pentagon W X Y Z :=
    Hom.ext (funext fun i => MonoidalCategory.pentagon (W.obj i) (X.obj i) (Y.obj i) (Z.obj i))
  triangle X Y :=
    Hom.ext (funext fun i => MonoidalCategory.triangle (X.obj i) (Y.obj i))

end Module

variable [T.Exact]

def flattenUnit : 𝟙_ T.Module ≅ T.flatten.obj (𝟙_ T.lift.Module) :=
  moduleIso (fun i => Iso.refl (𝟙_ (C i))) (by
    intro i j a
    erw [Iso.refl_hom,Iso.refl_hom,CategoryTheory.Functor.map_id,Category.id_comp,Category.comp_id]
    exact T.π_counit a)

def flattenTensor (X Y : T.lift.Module) :
    T.flatten.obj X ⊗ T.flatten.obj Y ≅ T.flatten.obj (X ⊗ Y) :=
  moduleIso (fun i => Iso.refl ((X.obj i).A ⊗ (Y.obj i).A)) (by
    intro i j a
    erw [Iso.refl_hom,Iso.refl_hom,CategoryTheory.Functor.map_id,Category.id_comp,Category.comp_id]
    change T.π a (X.obj j ⊗ Y.obj j) ≫ (T.split a _ _).f ≫ ((X.act a).f ⊗ₘ (Y.act a).f) =
      δ (T.F a) _ _ ≫ ((T.π a _ ≫ (X.act a).f) ⊗ₘ (T.π a _ ≫ (Y.act a).f))
    erw [T.π_split_assoc,tensorHom_comp_tensorHom])

def flattenCore : T.flatten.CoreMonoidal where
  εIso := T.flattenUnit
  μIso := T.flattenTensor
  μIso_hom_natural_left f Z := Module.Hom.ext (funext fun i =>
    (Category.comp_id ((f.f i).f ▷ (Z.obj i).A)).trans (Category.id_comp _).symm)
  μIso_hom_natural_right Z f := Module.Hom.ext (funext fun i =>
    (Category.comp_id ((Z.obj i).A ◁ (f.f i).f)).trans (Category.id_comp _).symm)
  associativity X Y Z := by
    apply Module.Hom.ext
    funext i
    change 𝟙 _ ▷ _ ≫ 𝟙 _ ≫ (α_ (X.obj i).A (Y.obj i).A (Z.obj i).A).hom =
      (α_ _ _ _).hom ≫ _ ◁ 𝟙 _ ≫ 𝟙 _
    simp
  left_unitality X := by
    apply Module.Hom.ext
    funext i
    change (λ_ (X.obj i).A).hom = 𝟙 _ ▷ _ ≫ 𝟙 _ ≫ (λ_ _).hom
    simp
  right_unitality X := by
    apply Module.Hom.ext
    funext i
    change (ρ_ (X.obj i).A).hom = _ ◁ 𝟙 _ ≫ 𝟙 _ ≫ (ρ_ _).hom
    simp

instance flattenMonoidal : T.flatten.Monoidal := T.flattenCore.toMonoidal

end CatLib.Polyad

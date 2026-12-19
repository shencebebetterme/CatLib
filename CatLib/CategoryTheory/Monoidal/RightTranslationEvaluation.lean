/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 11:05:00 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.RightTranslations

/-! # The tensor equivalence given by evaluation at the regular unit -/

@[expose] public section
noncomputable section
namespace CatLib.RightTranslation
open CategoryTheory MonoidalCategory Category
set_option maxHeartbeats 900000
set_option backward.defeqAttrib.useBackward true
variable {H : Type*} [Category* H] [MonoidalCategory H]

set_option backward.isDefEq.respectTransparency false

variable {A B : RightTranslation H}

def eval (H : Type*) [Category* H] [MonoidalCategory H] : RightTranslation H ⥤ H where
  obj A := A.run.obj (𝟙_ H)
  map f := f.app.app (𝟙_ H)

def value (A : RightTranslation H) (Y : H) : A.run.obj Y ≅ (eval H).obj A ⊗ Y :=
  A.run.mapIso (λ_ Y).symm ≪≫ A.σ (𝟙_ H) Y

@[reassoc] theorem value_natural (A : RightTranslation H) {Y Z : H} (r : Y ⟶ Z) :
    A.run.map r ≫ (A.value Z).hom =
      (A.value Y).hom ≫ (eval H).obj A ◁ r := by
  have e := A.natural (𝟙 (𝟙_ H)) r
  rw [A.run.map_id,id_tensorHom,id_tensorHom] at e
  simp only [value,Iso.trans_hom,Functor.mapIso_hom,Iso.symm_hom,assoc]
  rw [← A.run.map_comp_assoc,leftUnitor_inv_naturality,A.run.map_comp,assoc,e]
  rfl

@[reassoc] theorem value_hom (f : A ⟶ B) (Y : H) :
    f.app.app Y ≫ (B.value Y).hom = (A.value Y).hom ≫ (eval H).map f ▷ Y := by
  simp only [value,Iso.trans_hom,Functor.mapIso_hom,Iso.symm_hom,assoc]
  rw [← f.app.naturality_assoc,f.compat]
  rfl

@[reassoc] theorem value_compat (A : RightTranslation H) (X Y : H) :
    (A.value (X ⊗ Y)).hom ≫ (α_ _ X Y).inv =
      (A.σ X Y).hom ≫ (A.value X).hom ▷ Y := by
  have e := A.natural (λ_ X).inv (𝟙 Y)
  rw [tensorHom_id,tensorHom_id] at e
  simp only [value,Iso.trans_hom,Functor.mapIso_hom,Iso.symm_hom,comp_whiskerRight,assoc]
  erw [← A.pentagon (𝟙_ H) X Y,← A.run.map_comp_assoc,← reassoc_of% e]
  congr 2
  rw [leftUnitor_tensor_inv,assoc,Iso.hom_inv_id,comp_id]

theorem value_mul (A B : RightTranslation H) (X : H) :
    ((A ⊗ B).value X).hom = A.run.map (B.value X).hom ≫ (A.σ ((eval H).obj B) X).hom := by
  change A.run.map (B.run.map (λ_ X).inv) ≫ A.run.map _ ≫ _ = A.run.map (_ ≫ _) ≫ _
  rw [Functor.map_comp,assoc]
  rfl

def compare (A B : RightTranslation H) :
    (eval H).obj (A ⊗ B) ≅ (eval H).obj A ⊗ (eval H).obj B := A.value _

theorem compare_natural {C D : RightTranslation H} (f : A ⟶ B) (g : C ⟶ D) :
    (eval H).map (f ⊗ₘ g) ≫ (compare B D).hom =
      (compare A C).hom ≫ ((eval H).map f ⊗ₘ (eval H).map g) := by
  change (f.app.app ((eval H).obj C) ≫ B.run.map ((eval H).map g)) ≫ (B.value _).hom =
    (A.value _).hom ≫ _
  rw [assoc,value_natural,value_hom_assoc,tensorHom_def]

theorem compare_assoc (A B C : RightTranslation H) :
    (eval H).map (α_ A B C).inv ≫ (compare (A ⊗ B) C).hom ≫
      (compare A B).hom ▷ (eval H).obj C =
    (compare A (B ⊗ C)).hom ≫ (eval H).obj A ◁ (compare B C).hom ≫ (α_ _ _ _).inv := by
  change 𝟙 _ ≫ ((A ⊗ B).value ((eval H).obj C)).hom ≫ (A.value _).hom ▷ _ =
    (A.value (B.run.obj ((eval H).obj C))).hom ≫ _ ◁ (B.value _).hom ≫ _
  erw [id_comp,value_mul,assoc,← value_compat,← value_natural_assoc]

variable (H) in
instance : (eval H).Monoidal :=
  (coreMonoidalOfAssociativity (eval H) (Iso.refl _) (fun X Y => (compare X Y).symm)
    (by
      intro X Y Z W f r
      dsimp only [Iso.symm_hom]
      rw [Iso.comp_inv_eq,assoc,Iso.eq_inv_comp]
      exact (compare_natural f r).symm)
    (by
      intro X Y Z
      have h : (eval H).mapIso (α_ X Y Z).symm ≪≫ compare (X ⊗ Y) Z ≪≫
          whiskerRightIso (compare X Y) ((eval H).obj Z) =
          compare X (Y ⊗ Z) ≪≫ whiskerLeftIso ((eval H).obj X) (compare Y Z) ≪≫
            (α_ _ _ _).symm := Iso.ext (compare_assoc X Y Z)
      simpa only [Iso.trans_inv,Iso.symm_hom,Iso.symm_inv,CategoryTheory.Functor.mapIso_inv,
        whiskerLeftIso_inv,whiskerRightIso_inv,assoc] using congrArg Iso.inv h)).toMonoidal

theorem value_unit (A : RightTranslation H) :
    (A.value (𝟙_ H)).hom = (ρ_ ((eval H).obj A)).inv := by
  let : (tensorRight (𝟙_ H)).Faithful := Functor.Faithful.of_iso (rightUnitorNatIso H).symm
  apply (tensorRight (𝟙_ H)).map_injective
  apply (cancel_epi (A.value (𝟙_ H)).hom).mp
  change (A.run.map (λ_ (𝟙_ H)).inv ≫ (A.σ _ _).hom) ≫ (A.value _).hom ▷ _ =
    (A.value _).hom ≫ (ρ_ _).inv ▷ _
  rw [assoc,← value_compat,value_natural_assoc]
  congr 1
  exact triangle_assoc_comp_left_inv _ _

def represented (X : H) : RightTranslation H where
  run := tensorLeft X
  σ Y Z := (α_ X Y Z).symm
  natural f g := by
    change X ◁ (f ⊗ₘ g) ≫ (α_ _ _ _).inv = (α_ _ _ _).inv ≫ (X ◁ f ⊗ₘ g)
    simpa using associator_inv_naturality (𝟙 X) f g
  pentagon Y Z T := pentagon_inv

def act (f : (eval H).obj A ⟶ (eval H).obj B) :
    represented ((eval H).obj A) ⟶ represented ((eval H).obj B) :=
  ⟨(tensoringLeft H).map f,fun X Y => associator_inv_naturality_left f X Y⟩

def present (A : RightTranslation H) : A ≅ represented ((eval H).obj A) :=
  iso (NatIso.ofComponents A.value (fun f => A.value_natural f)) A.value_compat

variable (H) in
instance : (eval H).IsEquivalence where
  faithful := ⟨by
    intro A B f g h
    apply ext
    intro X
    rw [← cancel_mono (B.value X).hom,value_hom,value_hom,h]⟩
  full := ⟨by
    intro A B f
    refine ⟨A.present.hom ≫ act (A := A) (B := B) f ≫ B.present.inv,?_⟩
    change (A.value _).hom ≫ f ▷ (𝟙_ H) ≫ (B.value _).inv = f
    rw [← assoc,Iso.comp_inv_eq,value_unit,value_unit]
    exact (rightUnitor_inv_naturality f).symm⟩
  essSurj := ⟨fun X => ⟨represented X,⟨ρ_ X⟩⟩⟩

end CatLib.RightTranslation

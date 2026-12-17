/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 14:52:54 +08:00
-/
module

public import Mathlib.CategoryTheory.Monoidal.Functor
public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Interchange of translations on opposite sides of a functor

Comparisons with left and right translation can be composed. Their mixed
interchange relation is stable under composition on either side.
-/

@[expose] public section
noncomputable section
namespace CatLib.GeneratorInterchange
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    (F : C ⥤ D)

/-- Comparison of translations by a fixed pair of objects. -/
structure L (X : C) (U : D) where
  app (Y : C) : U ⊗ F.obj Y ≅ F.obj (X ⊗ Y)
  nat {Y Z : C} (f : Y ⟶ Z) :
    U ◁ F.map f ≫ (app Z).hom = (app Y).hom ≫ F.map (X ◁ f)

/-- Comparison of translations by a fixed pair of objects on the right. -/
structure R (Z : C) (V : D) where
  app (Y : C) : F.obj Y ⊗ V ≅ F.obj (Y ⊗ Z)
  nat {X Y : C} (f : X ⟶ Y) :
    F.map f ▷ V ≫ (app Y).hom = (app X).hom ≫ F.map (f ▷ Z)

attribute [reassoc] L.nat R.nat

variable {F} {A B X Y Z : C} {U V S T : D}

/-- The comparison square at a middle object. -/
def Square (l : L F X U) (r : R F Z V) (Y : C) : Prop :=
  (l.app Y).hom ▷ V ≫ (r.app (X ⊗ Y)).hom ≫ F.map (α_ X Y Z).hom =
    (α_ U (F.obj Y) V).hom ≫ U ◁ (r.app Y).hom ≫ (l.app (Y ⊗ Z)).hom

def Cross (l : L F X U) (r : R F Z V) : Prop := ∀ Y, Square l r Y

@[reassoc]
theorem Cross.eq {l : L F X U} {r : R F Z V} (h : Cross l r) (Y : C) :
    (l.app Y).hom ▷ V ≫ (r.app (X ⊗ Y)).hom ≫ F.map (α_ X Y Z).hom =
    (α_ U (F.obj Y) V).hom ≫ U ◁ (r.app Y).hom ≫ (l.app (Y ⊗ Z)).hom := h Y

def L.mul (l : L F A S) (m : L F B T) : L F (A ⊗ B) (S ⊗ T) where
  app Y := α_ S T (F.obj Y) ≪≫ S ◁ᵢ m.app Y ≪≫ l.app (B ⊗ Y) ≪≫ F.mapIso (α_ A B Y).symm
  nat := by
    intro Y Z f
    simp only [Iso.trans_hom,whiskerLeftIso_hom,Functor.mapIso_hom,Iso.symm_hom,Category.assoc]
    rw [associator_naturality_right_assoc,← whiskerLeft_comp_assoc,m.nat,
      whiskerLeft_comp,Category.assoc,l.nat_assoc,← F.map_comp,
      associator_inv_naturality_right,F.map_comp]

def R.mul (r : R F A S) (s : R F B T) : R F (A ⊗ B) (S ⊗ T) where
  app Y := (α_ (F.obj Y) S T).symm ≪≫ r.app Y ▷ᵢ T ≪≫ s.app (Y ⊗ A) ≪≫ F.mapIso (α_ Y A B)
  nat := by
    intro Y Z f
    simp only [Iso.trans_hom,whiskerRightIso_hom,Functor.mapIso_hom,Iso.symm_hom,Category.assoc]
    rw [associator_inv_naturality_left_assoc,← comp_whiskerRight_assoc,r.nat,
      comp_whiskerRight,Category.assoc,s.nat_assoc,← F.map_comp,
      associator_naturality_left,F.map_comp]

theorem Cross.mulLeft {l : L F A S} {m : L F B T} {r : R F Z V}
    (h : Cross l r) (k : Cross m r) : Cross (l.mul m) r := by
  intro Y
  have p : (α_ A B Y).inv ▷ Z ≫ (α_ (A ⊗ B) Y Z).hom =
      (α_ A (B ⊗ Y) Z).hom ≫ A ◁ (α_ B Y Z).hom ≫ (α_ A B (Y ⊗ Z)).inv := by monoidal
  unfold Square
  simp only [L.mul,Iso.trans_hom,whiskerLeftIso_hom,Iso.symm_hom,Functor.mapIso_hom,
    comp_whiskerRight,Category.assoc]
  rw [r.nat_assoc,← F.map_comp,p,F.map_comp,F.map_comp,h.eq_assoc,
    ← l.nat_assoc,associator_naturality_middle_assoc,← whiskerLeft_comp_assoc,
    ← whiskerLeft_comp_assoc,Category.assoc,k.eq,whiskerLeft_comp,whiskerLeft_comp]
  monoidal

theorem Cross.mulRight {l : L F X U} {r : R F A S} {s : R F B T}
    (h : Cross l r) (k : Cross l s) : Cross l (r.mul s) := by
  intro Y
  have p : (α_ (X ⊗ Y) A B).hom ≫ (α_ X Y (A ⊗ B)).hom =
      (α_ X Y A).hom ▷ B ≫ (α_ X (Y ⊗ A) B).hom ≫ X ◁ (α_ Y A B).hom := by monoidal
  unfold Square
  simp only [R.mul,Iso.trans_hom,whiskerRightIso_hom,Iso.symm_hom,Functor.mapIso_hom,
    whiskerLeft_comp,Category.assoc]
  rw [← F.map_comp,p,F.map_comp,F.map_comp,← s.nat_assoc,associator_inv_naturality_left_assoc,
    ← comp_whiskerRight_assoc,← comp_whiskerRight_assoc,Category.assoc,h.eq,comp_whiskerRight,
    comp_whiskerRight,Category.assoc,Category.assoc,k.eq_assoc,← l.nat]
  monoidal

def L.change (l : L F X U) (a : X ≅ A) (u : S ≅ U) : L F A S where
  app Y := u ▷ᵢ F.obj Y ≪≫ l.app Y ≪≫ F.mapIso (a ▷ᵢ Y)
  nat := by
    intro Y Z f
    simp only [Iso.trans_hom,whiskerRightIso_hom,Functor.mapIso_hom,Category.assoc]
    rw [whisker_exchange_assoc,l.nat_assoc,← F.map_comp,whisker_exchange,F.map_comp]

def R.change (r : R F Z V) (b : Z ≅ B) (v : T ≅ V) : R F B T where
  app Y := F.obj Y ◁ᵢ v ≪≫ r.app Y ≪≫ F.mapIso (Y ◁ᵢ b)
  nat := by
    intro X Y f
    simp only [Iso.trans_hom,whiskerLeftIso_hom,Functor.mapIso_hom,Category.assoc]
    rw [← whisker_exchange_assoc,r.nat_assoc,← F.map_comp,← whisker_exchange,F.map_comp]

theorem Cross.changeLeft {l : L F X U} {r : R F Z V} (h : Cross l r)
    (a : X ≅ A) (u : S ≅ U) : Cross (l.change a u) r := by
  intro Y
  unfold Square
  simp only [L.change,Iso.trans_hom,whiskerRightIso_hom,Functor.mapIso_hom,
    comp_whiskerRight,Category.assoc]
  rw [r.nat_assoc,← F.map_comp,associator_naturality_left,F.map_comp,h.eq_assoc,
    associator_naturality_left_assoc,← whisker_exchange_assoc]

theorem Cross.changeRight {l : L F X U} {r : R F Z V} (h : Cross l r)
    (b : Z ≅ B) (v : T ≅ V) : Cross l (r.change b v) := by
  intro Y
  unfold Square
  simp only [R.change,Iso.trans_hom,whiskerLeftIso_hom,Functor.mapIso_hom,
    whiskerLeft_comp,Category.assoc]
  rw [← F.map_comp,associator_naturality_right,F.map_comp,← whisker_exchange_assoc,
    h.eq_assoc,← l.nat]
  monoidal

def L.one (F : C ⥤ D) : L F (𝟙_ C) (𝟙_ D) where
  app Y := λ_ (F.obj Y) ≪≫ F.mapIso (λ_ Y).symm
  nat := by
    intro X Y f
    simp only [Iso.trans_hom,Iso.symm_hom,Functor.mapIso_hom,Category.assoc]
    rw [leftUnitor_naturality_assoc,← F.map_comp,leftUnitor_inv_naturality,F.map_comp]

def R.one (F : C ⥤ D) : R F (𝟙_ C) (𝟙_ D) where
  app Y := ρ_ (F.obj Y) ≪≫ F.mapIso (ρ_ Y).symm
  nat := by
    intro X Y f
    simp only [Iso.trans_hom,Iso.symm_hom,Functor.mapIso_hom,Category.assoc]
    rw [rightUnitor_naturality_assoc,← F.map_comp,rightUnitor_inv_naturality,F.map_comp]

theorem Cross.oneLeft (r : R F Z V) : Cross (L.one F) r := by
  intro Y
  have p : (λ_ Y).inv ▷ Z ≫ (α_ (𝟙_ C) Y Z).hom = (λ_ (Y ⊗ Z)).inv := by monoidal
  unfold Square
  simp only [L.one,Iso.trans_hom,Iso.symm_hom,Functor.mapIso_hom,comp_whiskerRight,Category.assoc]
  rw [r.nat_assoc,← F.map_comp,p]
  monoidal

theorem Cross.oneRight (l : L F X U) : Cross l (R.one F) := by
  intro Y
  have p : (ρ_ (X ⊗ Y)).inv ≫ (α_ X Y (𝟙_ C)).hom = X ◁ (ρ_ Y).inv := by monoidal
  unfold Square
  simp only [R.one,Iso.trans_hom,Iso.symm_hom,Functor.mapIso_hom,whiskerLeft_comp,Category.assoc]
  rw [← F.map_comp,p,l.nat]
  monoidal

variable (e : 𝟙_ D ≅ F.obj (𝟙_ C))

def L.norm (l : L F X (F.obj X)) : Prop :=
  F.obj X ◁ e.hom ≫ (l.app (𝟙_ C)).hom ≫ F.map (ρ_ X).hom = (ρ_ (F.obj X)).hom

def R.norm (r : R F Z (F.obj Z)) : Prop :=
  e.hom ▷ F.obj Z ≫ (r.app (𝟙_ C)).hom ≫ F.map (λ_ Z).hom = (λ_ (F.obj Z)).hom

def L.base (l : L F X U) : U ≅ F.obj X :=
  (ρ_ U).symm ≪≫ U ◁ᵢ e ≪≫ l.app (𝟙_ C) ≪≫ F.mapIso (ρ_ X)

def R.base (r : R F Z V) : V ≅ F.obj Z :=
  (λ_ V).symm ≪≫ e ▷ᵢ V ≪≫ r.app (𝟙_ C) ≪≫ F.mapIso (λ_ Z)

def L.normal (l : L F X U) : L F X (F.obj X) :=
  l.change (Iso.refl _) (l.base e).symm

def R.normal (r : R F Z V) : R F Z (F.obj Z) :=
  r.change (Iso.refl _) (r.base e).symm

theorem L.normal_norm (l : L F X U) : (l.normal e).norm e := by
  unfold norm
  simp only [normal,change,Iso.trans_hom,Iso.symm_hom,whiskerRightIso_hom,Functor.mapIso_hom,
    Iso.refl_hom,id_whiskerRight,Functor.map_id,Category.comp_id]
  rw [Category.assoc,whisker_exchange_assoc]
  have p : U ◁ e.hom ≫ (l.app (𝟙_ C)).hom ≫ F.map (ρ_ X).hom =
      (ρ_ U).hom ≫ (l.base e).hom := by simp [base]
  rw [p,rightUnitor_naturality_assoc,Iso.inv_hom_id,Category.comp_id]

theorem R.normal_norm (r : R F Z V) : (r.normal e).norm e := by
  unfold norm
  simp only [normal,change,Iso.trans_hom,Iso.symm_hom,whiskerLeftIso_hom,Functor.mapIso_hom,
    Iso.refl_hom,whiskerLeft_id,Functor.map_id,Category.comp_id]
  rw [Category.assoc,← whisker_exchange_assoc]
  have p : e.hom ▷ V ≫ (r.app (𝟙_ C)).hom ≫ F.map (λ_ Z).hom =
      (λ_ V).hom ≫ (r.base e).hom := by simp [base]
  rw [p,leftUnitor_naturality_assoc,Iso.inv_hom_id,Category.comp_id]

/-- Interchange at the tensor unit identifies the normalized maps. -/
theorem Cross.agree {l : L F X (F.obj X)} {r : R F Z (F.obj Z)}
    (h : Cross l r) (p : l.norm e) (q : r.norm e) :
    (r.app X).hom = (l.app Z).hom := by
  unfold L.norm at p
  unfold R.norm at q
  let U := F.obj X
  let V := F.obj Z
  have u := congrArg (fun f => (U ◁ e.hom) ▷ V ≫ f ≫ F.map (X ◁ (λ_ Z).hom)) (h.eq (𝟙_ C))
  dsimp only [U,V] at u
  simp only [Category.assoc] at u
  rw [← F.map_comp,triangle,← r.nat,← comp_whiskerRight_assoc,
    ← comp_whiskerRight_assoc,Category.assoc,p,associator_naturality_middle_assoc,← l.nat,
    ← whiskerLeft_comp_assoc,← whiskerLeft_comp_assoc,Category.assoc,q,triangle_assoc] at u
  exact (cancel_epi ((ρ_ (F.obj X)).hom ▷ F.obj Z)).mp u

end CatLib.GeneratorInterchange

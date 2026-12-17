/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 23:08:53 +08:00
-/
module

public import CatLib.FusionCategory.Sphericalization.BalancedFusion
public import CatLib.TensorCategory.Pivotal.PivotalPair

/-! # The order-four subcategory of the pivotal cover

Fix a natural balanced comparison `j : 𝟭 C ≅ doubleDual C`. For a pivotal pair
`(X, φ)`, write `q = φ ≫ j⁻¹`. Its square compares the square of the lift
with the canonical fourth dual. Requiring `q ^ 4 = 1` allows precisely the
four scalar lifts on each simple in Lin–Wang–Zheng, Theorem 3.1.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuarterCover

open CategoryTheory MonoidalCategory FusionCenter
open BalancedCover (comparison)
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "j" => comparison (C := C)

/-- The ratio of a chosen lift to the fixed balanced comparison. -/
def phase {X : C} (φ : X ≅ (doubleDual C).obj X) : X ⟶ X :=
  φ.hom ≫ (j).inv.app X

/-- The objects of the order-four cover are pivotal pairs with `(φ ≫ j⁻¹)⁴ = 1`. -/
structure Cover (C : Type*) [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)] where
  obj : C
  lift : obj ≅ (doubleDual C).obj obj
  order : (phase lift ≫ phase lift) ≫ (phase lift ≫ phase lift) = 𝟙 obj

/-- The corresponding object of the pivotal cover. -/
def pair (A : Cover C) : PivotalPair C := ⟨A.obj, A.lift⟩

instance : Category (Cover C) where
  Hom A B := pair A ⟶ pair B
  id A := 𝟙 (pair A)
  comp f g := CategoryStruct.comp (obj := PivotalPair C) f g
  id_comp _ := Category.id_comp _
  comp_id _ := Category.comp_id _
  assoc _ _ _ := Category.assoc _ _ _

/-- Forget the choice of lift, retaining the underlying intertwiner. -/
def forget (C : Type*) [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)] :
    Cover C ⥤ C where
  obj A := A.obj
  map f := f.1

instance : (forget C).Faithful where map_injective := Subtype.ext

/-- An isomorphism downstairs commuting with the lifts gives one upstairs. -/
def isoMk {A B : Cover C} (e : A.obj ≅ B.obj)
    (h : e.hom ≫ B.lift.hom = A.lift.hom ≫ (doubleDual C).map e.hom) : A ≅ B :=
  let d := PivotalPair.isoMk (X := pair A) (Y := pair B) e h
  ⟨d.hom, d.inv, d.hom_inv_id, d.inv_hom_id⟩

theorem phase_lift {X : C} (φ : X ≅ (doubleDual C).obj X) :
    phase φ ≫ (j).hom.app X = φ.hom := by simp [phase]

/-- Intertwining the lifts amounts to commuting with their phases. -/
theorem hom_iff {A B : Cover C} (f : A.obj ⟶ B.obj) :
    f ≫ B.lift.hom = A.lift.hom ≫ (doubleDual C).map f ↔
      f ≫ phase B.lift = phase A.lift ≫ f := by
  have hn : f ≫ (j).hom.app B.obj = (j).hom.app A.obj ≫ (doubleDual C).map f :=
    (j).hom.naturality f
  rw [← cancel_mono ((j).hom.app B.obj), Category.assoc, phase_lift, Category.assoc,
    hn, ← Category.assoc, phase_lift]

/-- A fourth root of the identity specifies an object in the cover. -/
def ofPhase (X : C) (q : X ⟶ X) (hq : (q ≫ q) ≫ (q ≫ q) = 𝟙 X) : Cover C where
  obj := X
  lift := (show X ≅ X from ⟨q, q ≫ q ≫ q, by rwa [← Category.assoc], by
    simpa only [Category.assoc] using hq⟩) ≪≫ (j).app X
  order := by
    change let a := (q ≫ (j).hom.app X) ≫ (j).inv.app X
           (a ≫ a) ≫ (a ≫ a) = 𝟙 X
    simpa using hq

@[simp] theorem ofPhase_phase (X : C) (q : X ⟶ X) (hq) :
    phase (ofPhase X q hq).lift = q := by
  change (q ≫ (j).hom.app X) ≫ (j).inv.app X = q
  simp

/-- The even part consists of normalized lifts from the sphericalization. -/
def even (A : BalancedCover.Cover C) : Cover C where
  obj := A.obj
  lift := A.lift.1
  order := by
    have e : phase A.lift.1 ≫ phase A.lift.1 = 𝟙 A.obj := SphericalCover.involution_sq j A
    rw [e, Category.id_comp]

/-- Multiplication of the lift by `i` gives the odd part of the cover. -/
def odd (A : BalancedCover.Cover C) : Cover C where
  obj := A.obj
  lift := FusionCenter.scaleIso ℂ A.lift.1 Complex.I Complex.I_ne_zero
  order := by
    let q := phase A.lift.1
    have e : q ≫ q = 𝟙 A.obj := SphericalCover.involution_sq j A
    have h : phase (FusionCenter.scaleIso ℂ A.lift.1 Complex.I Complex.I_ne_zero) = Complex.I • q :=
      Linear.smul_comp ..
    have sq : (Complex.I • q) ≫ (Complex.I • q) = -𝟙 A.obj := by
      rw [Linear.smul_comp, Linear.comp_smul, e, smul_smul, Complex.I_mul_I, neg_one_smul]
    rw [h, sq]
    simp

/-- The intertwiners are a linear subspace of the morphisms downstairs. -/
def homSubmodule (A B : Cover C) : Submodule ℂ (A.obj ⟶ B.obj) where
  carrier := {f | f ≫ B.lift.hom = A.lift.hom ≫ (doubleDual C).map f}
  zero_mem' := by simp
  add_mem' {f g} hf hg := by
    simp only [Set.mem_ofPred_eq] at hf hg ⊢
    rw [Preadditive.add_comp, Functor.map_add, Preadditive.comp_add, hf, hg]
  smul_mem' r f hf := by
    simp only [Set.mem_ofPred_eq] at hf ⊢
    rw [Functor.map_smul, Linear.comp_smul, Linear.smul_comp, hf]

instance : Preadditive (Cover C) where
  homGroup A B := inferInstanceAs (AddCommGroup (homSubmodule A B))
  add_comp _ _ _ f g h := Subtype.ext (Preadditive.add_comp _ _ _ f.1 g.1 h.1)
  comp_add _ _ _ f g h := Subtype.ext (Preadditive.comp_add _ _ _ f.1 g.1 h.1)

instance : Linear ℂ (Cover C) where
  homModule A B := inferInstanceAs (Module ℂ (homSubmodule A B))
  smul_comp _ _ _ r f g := Subtype.ext (Linear.smul_comp _ _ _ r f.1 g.1)
  comp_smul _ _ _ f r g := Subtype.ext (Linear.comp_smul _ _ _ f.1 r g.1)

instance : (forget C).Additive where map_add := by intros; rfl
instance : (forget C).Linear ℂ where map_smul := by intros; rfl

end CatLib.QuarterCover

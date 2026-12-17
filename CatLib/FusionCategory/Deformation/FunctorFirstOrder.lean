/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 11:18:14 +08:00
-/
module

public import Mathlib.Algebra.Module.Prod
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.CategoryTheory.Linear.FunctorCategory

/-! # The first-order extension of a linear monoidal category

For a preadditive category `D`, the objects of `FirstOrder D` are those of `D`
and morphisms are pairs `f + ε u`, with `ε² = 0`. The product rule determines
composition and tensor product. Every isomorphism lifts with any prescribed
first-order term. No semisimplicity or field hypothesis is needed.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits MonoidalPreadditive
set_option backward.isDefEq.respectTransparency false

/-- The objects of `D[ε]/(ε²)` are the objects of `D`. -/
structure FirstOrder (D : Type*) where
  obj : D

namespace FirstOrder
variable {D : Type*} [Category* D] [Preadditive D]

instance : Category (FirstOrder D) where
  Hom X Y := (X.obj ⟶ Y.obj) × (X.obj ⟶ Y.obj)
  id X := (𝟙 X.obj,0)
  comp f g := (f.1 ≫ g.1,f.2 ≫ g.1 + f.1 ≫ g.2)
  id_comp := by intros; apply Prod.ext <;> simp
  comp_id := by intros; apply Prod.ext <;> simp
  assoc := by
    intros
    apply Prod.ext <;> simp [Preadditive.add_comp,Preadditive.comp_add,add_assoc]

variable {X Y Z : FirstOrder D}

/-- The constant coefficient of `f + ε u`. -/
abbrev base (f : X ⟶ Y) : X.obj ⟶ Y.obj := f.1

/-- The tangent coefficient of `f + ε u`. -/
abbrev tangent (f : X ⟶ Y) : X.obj ⟶ Y.obj := f.2

@[ext] theorem ext_hom {f g : X ⟶ Y} (h : base f = base g) (t : tangent f = tangent g) :
    f = g := Prod.ext h t

@[simp] theorem base_id (X : FirstOrder D) : base (𝟙 X) = 𝟙 X.obj := rfl
@[simp] theorem tangent_id (X : FirstOrder D) : tangent (𝟙 X) = 0 := rfl
@[simp] theorem base_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    base (f ≫ g) = base f ≫ base g := rfl
@[simp] theorem tangent_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    tangent (f ≫ g) = tangent f ≫ base g + base f ≫ tangent g := rfl

/-- Lift `f` to `f + ε u`. The inverse has derivative `-f⁻¹ u f⁻¹`. -/
def liftIso (f : X.obj ≅ Y.obj) (u : X.obj ⟶ Y.obj) : X ≅ Y where
  hom := (f.hom,u)
  inv := (f.inv,-(f.inv ≫ u ≫ f.inv))
  hom_inv_id := by
    apply Prod.ext
    · exact f.hom_inv_id
    · change u ≫ f.inv + f.hom ≫ (-(f.inv ≫ u ≫ f.inv)) = 0
      simp
  inv_hom_id := by
    apply Prod.ext
    · exact f.inv_hom_id
    · change (-(f.inv ≫ u ≫ f.inv)) ≫ f.hom + f.inv ≫ u = 0
      simp

/-- The inclusion `D ⥤ D[ε]/(ε²)`, sending `f` to `f + ε 0`. -/
def inclusion (D : Type*) [Category* D] [Preadditive D] : D ⥤ FirstOrder D where
  obj X := ⟨X⟩
  map f := (f,0)
  map_comp := by intros; apply Prod.ext <;> simp [base,tangent]

/-- Reduction modulo `ε` sends `f + ε u` to `f`. -/
def reduction (D : Type*) [Category* D] [Preadditive D] : FirstOrder D ⥤ D where
  obj X := X.obj
  map f := f.1

theorem inclusion_reduction (D : Type*) [Category* D] [Preadditive D] :
    inclusion D ⋙ reduction D = 𝟭 D := rfl

instance : Preadditive (FirstOrder D) where
  homGroup X Y := inferInstanceAs (AddCommGroup ((X.obj ⟶ Y.obj) × (X.obj ⟶ Y.obj)))
  add_comp _ _ _ f g h := by
    apply ext_hom
    · exact Preadditive.add_comp _ _ _ (base f) (base g) (base h)
    · change (tangent f + tangent g) ≫ base h + (base f + base g) ≫ tangent h =
        tangent (f ≫ h) + tangent (g ≫ h)
      simp only [Preadditive.add_comp,tangent_comp]
      abel
  comp_add _ _ _ f g h := by
    apply ext_hom
    · exact Preadditive.comp_add _ _ _ (base f) (base g) (base h)
    · change tangent f ≫ (base g + base h) + base f ≫ (tangent g + tangent h) =
        tangent (f ≫ g) + tangent (f ≫ h)
      simp only [Preadditive.comp_add,tangent_comp]
      abel

@[simp] theorem base_add (f g : X ⟶ Y) : base (f + g) = base f + base g := rfl
@[simp] theorem tangent_add (f g : X ⟶ Y) : tangent (f + g) = tangent f + tangent g := rfl
@[simp] theorem base_zero : base (0 : X ⟶ Y) = 0 := rfl
@[simp] theorem tangent_zero : tangent (0 : X ⟶ Y) = 0 := rfl

instance (k : Type*) [Semiring k] [Linear k D] : Linear k (FirstOrder D) where
  homModule X Y := inferInstanceAs (Module k ((X.obj ⟶ Y.obj) × (X.obj ⟶ Y.obj)))
  smul_comp _ _ _ r f g := by
    apply ext_hom
    · exact Linear.smul_comp _ _ _ r (base f) (base g)
    · change (r • tangent f) ≫ base g + (r • base f) ≫ tangent g = r • tangent (f ≫ g)
      simp [smul_add]
  comp_smul _ _ _ f r g := by
    apply ext_hom
    · exact Linear.comp_smul _ _ _ (base f) r (base g)
    · change tangent f ≫ (r • base g) + base f ≫ (r • tangent g) = r • tangent (f ≫ g)
      simp [smul_add]

@[simp] theorem base_smul {k : Type*} [Semiring k] [Linear k D] (r : k) (f : X ⟶ Y) :
    base (r • f) = r • base f := rfl
@[simp] theorem tangent_smul {k : Type*} [Semiring k] [Linear k D] (r : k) (f : X ⟶ Y) :
    tangent (r • f) = r • tangent f := rfl

@[simp] theorem base_inclusion {U V : D} (f : U ⟶ V) : base ((inclusion D).map f) = f := rfl
@[simp] theorem tangent_inclusion {U V : D} (f : U ⟶ V) : tangent ((inclusion D).map f) = 0 := rfl

instance : (inclusion D).Additive where
  map_add := by intros; apply ext_hom <;> simp

instance : (reduction D).Additive where
  map_add := by intros; rfl

instance (k : Type*) [Semiring k] [Linear k D] : (inclusion D).Linear k where
  map_smul := by intros; apply ext_hom <;> simp

instance (k : Type*) [Semiring k] [Linear k D] : (reduction D).Linear k where
  map_smul := by intros; rfl

variable [MonoidalCategory D]

instance : MonoidalCategoryStruct (FirstOrder D) where
  tensorObj X Y := ⟨X.obj ⊗ Y.obj⟩
  whiskerLeft X {_ _} f := (X.obj ◁ base f,X.obj ◁ tangent f)
  whiskerRight f Y := (base f ▷ Y.obj,tangent f ▷ Y.obj)
  tensorHom f g := (base f ⊗ₘ base g,(tangent f ⊗ₘ base g) + (base f ⊗ₘ tangent g))
  tensorUnit := ⟨𝟙_ D⟩
  associator X Y Z := liftIso (α_ X.obj Y.obj Z.obj) 0
  leftUnitor X := liftIso (λ_ X.obj) 0
  rightUnitor X := liftIso (ρ_ X.obj) 0

@[simp] theorem obj_tensor (X Y : FirstOrder D) : (X ⊗ Y).obj = X.obj ⊗ Y.obj := rfl
@[simp] theorem obj_unit : (𝟙_ (FirstOrder D)).obj = 𝟙_ D := rfl
@[simp] theorem base_tensor {X' Y' : FirstOrder D} (f : X ⟶ Y) (g : X' ⟶ Y') :
    base (f ⊗ₘ g) = base f ⊗ₘ base g := rfl
@[simp] theorem tangent_tensor {X' Y' : FirstOrder D} (f : X ⟶ Y) (g : X' ⟶ Y') :
    tangent (f ⊗ₘ g) = (tangent f ⊗ₘ base g) + (base f ⊗ₘ tangent g) := rfl
@[simp] theorem base_associator (X Y Z : FirstOrder D) :
    base (α_ X Y Z).hom = (α_ X.obj Y.obj Z.obj).hom := rfl
@[simp] theorem tangent_associator (X Y Z : FirstOrder D) :
    tangent (α_ X Y Z).hom = 0 := rfl
@[simp] theorem base_leftUnitor (X : FirstOrder D) :
    base (λ_ X).hom = (λ_ X.obj).hom := rfl
@[simp] theorem tangent_leftUnitor (X : FirstOrder D) : tangent (λ_ X).hom = 0 := rfl
@[simp] theorem base_rightUnitor (X : FirstOrder D) :
    base (ρ_ X).hom = (ρ_ X.obj).hom := rfl
@[simp] theorem tangent_rightUnitor (X : FirstOrder D) : tangent (ρ_ X).hom = 0 := rfl
@[simp] theorem base_whiskerLeft (X : FirstOrder D) (f : Y ⟶ Z) :
    base (X ◁ f) = X.obj ◁ base f := rfl
@[simp] theorem tangent_whiskerLeft (X : FirstOrder D) (f : Y ⟶ Z) :
    tangent (X ◁ f) = X.obj ◁ tangent f := rfl
@[simp] theorem base_whiskerRight (f : X ⟶ Y) (Z : FirstOrder D) :
    base (f ▷ Z) = base f ▷ Z.obj := rfl
@[simp] theorem tangent_whiskerRight (f : X ⟶ Y) (Z : FirstOrder D) :
    tangent (f ▷ Z) = tangent f ▷ Z.obj := rfl

variable [MonoidalPreadditive D]

instance : MonoidalCategory (FirstOrder D) := MonoidalCategory.ofTensorHom
  (id_tensorHom_id := by intros; apply ext_hom <;> simp)
  (id_tensorHom := by intros; apply ext_hom <;> simp)
  (tensorHom_id := by intros; apply ext_hom <;> simp)
  (tensorHom_comp_tensorHom := by
    intros
    apply ext_hom <;> simp [add_tensor,tensor_add,Preadditive.comp_add,Preadditive.add_comp]
    abel)
  (associator_naturality := by
    intros
    apply ext_hom <;> simp [add_tensor,tensor_add,Preadditive.comp_add,Preadditive.add_comp,
      add_assoc])
  (leftUnitor_naturality := by intros; apply ext_hom <;> simp)
  (rightUnitor_naturality := by intros; apply ext_hom <;> simp)
  (pentagon := by intros; apply ext_hom <;> simp)
  (triangle := by intros; apply ext_hom <;> simp)

instance : MonoidalPreadditive (FirstOrder D) where
  whiskerLeft_zero := by intros; apply ext_hom <;> simp
  zero_whiskerRight := by intros; apply ext_hom <;> simp
  whiskerLeft_add := by intros; apply ext_hom <;> simp
  add_whiskerRight := by intros; apply ext_hom <;> simp

instance (k : Type*) [Semiring k] [Linear k D] [MonoidalLinear k D] :
    MonoidalLinear k (FirstOrder D) where
  whiskerLeft_smul := by intros; apply ext_hom <;> simp
  smul_whiskerRight := by intros; apply ext_hom <;> simp

/-- The inclusion preserves tensors on the nose, with both comparison maps identities. -/
instance : (inclusion D).Monoidal :=
  Functor.CoreMonoidal.toMonoidal (F := inclusion D)
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := by intros; apply ext_hom <;> simp [inclusion,base,tangent]
      μIso_hom_natural_right := by intros; apply ext_hom <;> simp [inclusion,base,tangent]
      associativity := by intros; apply ext_hom <;> simp [inclusion,base,tangent]
      left_unitality := by intros; apply ext_hom <;> simp [inclusion,base,tangent]
      right_unitality := by intros; apply ext_hom <;> simp [inclusion,base,tangent] }

/-- Reduction modulo `ε` is strong monoidal, with identity constraints. -/
instance : (reduction D).Monoidal :=
  Functor.CoreMonoidal.toMonoidal (F := reduction D)
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := by intros; simp [reduction]
      μIso_hom_natural_right := by intros; simp [reduction]
      associativity := by intros; simp [reduction]
      left_unitality := by intros; simp [reduction]
      right_unitality := by intros; simp [reduction] }

end FirstOrder
end CatLib

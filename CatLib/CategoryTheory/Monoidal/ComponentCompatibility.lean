/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:55:22 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.TensorCompatibility
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Tensor products of components of a comparison with the identity

Given proposed components at a set of objects, their tensor products
are forced. Compatibility with morphisms is preserved by composition,
tensor products, associators and unitors, before constructing a global
natural transformation.
-/

@[expose] public section
noncomputable section
namespace CatLib.MonoidalComparison
open CategoryTheory MonoidalCategory Functor.LaxMonoidal
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C] {F : C ⥤ C} [F.Monoidal]
    {X Y Z T : C}

def tensor (i : X ≅ F.obj X) (j : Y ≅ F.obj Y) : X ⊗ Y ≅ F.obj (X ⊗ Y) :=
  (i ⊗ᵢ j) ≪≫ Functor.Monoidal.μIso F X Y

theorem tensor_hom (i : X ≅ F.obj X) (j : Y ≅ F.obj Y) :
    (tensor i j).hom = (i.hom ⊗ₘ j.hom) ≫ μ F X Y := rfl

def Compatible (i : X ≅ F.obj X) (j : Y ≅ F.obj Y) (f : X ⟶ Y) : Prop :=
  f ≫ j.hom = i.hom ≫ F.map f

namespace Compatible
variable {i : X ≅ F.obj X} {j : Y ≅ F.obj Y} {k : Z ≅ F.obj Z} {l : T ≅ F.obj T}

omit [MonoidalCategory C] [F.Monoidal] in
theorem identity (i : X ≅ F.obj X) : Compatible i i (𝟙 X) := by
  simp [Compatible]

omit [MonoidalCategory C] [F.Monoidal] in
theorem comp {f : X ⟶ Y} {g : Y ⟶ Z} (h : Compatible i j f) (p : Compatible j k g) :
    Compatible i k (f ≫ g) := by
  unfold Compatible at *
  rw [Category.assoc,p,← Category.assoc,h,Category.assoc,F.map_comp]

omit [MonoidalCategory C] [F.Monoidal] in
theorem cancel {f : X ⟶ Y} [Epi f] {g : Y ⟶ Z} (h : Compatible i j f)
    (p : Compatible i k (f ≫ g)) : Compatible j k g := by
  unfold Compatible at *
  apply (cancel_epi f).mp
  rw [← Category.assoc,p,F.map_comp,← Category.assoc f,h,Category.assoc]

omit [MonoidalCategory C] [F.Monoidal] in
theorem inv {e : X ≅ Y} (h : Compatible i j e.hom) : Compatible j i e.inv :=
  h.cancel (by rw [e.hom_inv_id]; exact identity i)

theorem product {f : X ⟶ Y} {g : Z ⟶ T} (h : Compatible i j f) (p : Compatible k l g) :
    Compatible (tensor i k) (tensor j l) (f ⊗ₘ g) := by
  unfold Compatible at *
  rw [tensor_hom,tensor_hom,tensorHom_comp_tensorHom_assoc,h,p,Category.assoc,← μ_natural,
    tensorHom_comp_tensorHom_assoc]

theorem right {f : X ⟶ Y} (h : Compatible i j f) (k : Z ≅ F.obj Z) :
    Compatible (tensor i k) (tensor j k) (f ▷ Z) := by
  rw [← tensorHom_id]
  exact h.product (identity k)

theorem of_right [(tensorRight Z).Faithful] {f : X ⟶ Y}
    (h : Compatible (tensor i k) (tensor j k) (f ▷ Z)) : Compatible i j f := by
  unfold Compatible at *
  rw [tensor_hom,tensor_hom,← tensorHom_id,tensorHom_comp_tensorHom_assoc,Category.id_comp,
    Category.assoc,← μ_natural,tensorHom_comp_tensorHom_assoc,F.map_id,Category.comp_id,
    cancel_mono,tensorHom_def,tensorHom_def,cancel_mono] at h
  exact (tensorRight Z).map_injective h

theorem left {f : X ⟶ Y} (h : Compatible i j f) (k : Z ≅ F.obj Z) :
    Compatible (tensor k i) (tensor k j) (Z ◁ f) := by
  rw [← id_tensorHom]
  exact (identity k).product h

theorem associator (i : X ≅ F.obj X) (j : Y ≅ F.obj Y) (k : Z ≅ F.obj Z) :
    Compatible (tensor (tensor i j) k) (tensor i (tensor j k)) (α_ X Y Z).hom := by
  have r : (tensor i j).hom ⊗ₘ k.hom =
      ((i.hom ⊗ₘ j.hom) ⊗ₘ k.hom) ≫ (μ F X Y) ▷ F.obj Z := by
    rw [← tensorHom_id,tensorHom_comp_tensorHom,Category.comp_id,tensor_hom]
  have l : i.hom ⊗ₘ (tensor j k).hom =
      (i.hom ⊗ₘ (j.hom ⊗ₘ k.hom)) ≫ F.obj X ◁ μ F Y Z := by
    rw [← id_tensorHom,tensorHom_comp_tensorHom,Category.comp_id,tensor_hom]
  unfold Compatible
  rw [tensor_hom i (tensor j k),tensor_hom (tensor i j) k,l,r,
    Category.assoc,Category.assoc,Category.assoc,associativity,
    associator_naturality_assoc]

theorem leftUnit (i : X ≅ F.obj X) :
    Compatible i (tensor (Functor.Monoidal.εIso F) i) (λ_ X).inv := by
  unfold Compatible
  rw [tensor_hom,tensorHom_def',Category.assoc,← leftUnitor_inv_naturality_assoc]
  exact congrArg (i.hom ≫ ·) (left_unitality_inv F X)

omit [MonoidalCategory C] [F.Monoidal] in
theorem equal {j' : Y ≅ F.obj Y} {f : X ⟶ Y} [Epi f]
    (h : Compatible i j f) (p : Compatible i j' f) : j = j' :=
  Iso.ext ((cancel_epi f).mp (Eq.trans h (Eq.symm p)))

end Compatible

omit [MonoidalCategory C] [F.Monoidal] in
theorem naturality (e : 𝟭 C ≅ F) (f : X ⟶ Y) :
    Compatible (e.app X) (e.app Y) f := e.hom.naturality f

/-- A single tensor comparison at a pair of objects. -/
def At (e : 𝟭 C ≅ F) (X Y : C) : Prop :=
  e.app (X ⊗ Y) = tensor (e.app X) (e.app Y)

theorem At.assoc {e : 𝟭 C ≅ F} (ij : At e X Y) (jk : At e Y Z)
    (p : At e (X ⊗ Y) Z) : At e X (Y ⊗ Z) := by
  have h := naturality e (α_ X Y Z).hom
  unfold At at *
  rw [p,ij] at h
  rw [jk]
  exact h.equal (Compatible.associator _ _ _)

theorem At.assoc_inv {e : 𝟭 C ≅ F} (ij : At e X Y) (jk : At e Y Z)
    (p : At e X (Y ⊗ Z)) : At e (X ⊗ Y) Z := by
  have h := naturality e (α_ X Y Z).inv
  unfold At at *
  rw [p,jk] at h
  rw [ij]
  exact h.equal (Compatible.associator _ _ _).inv

theorem At.of_iso {e : 𝟭 C ≅ F} (h : At e X Y) (a : X ≅ Z) (b : Y ≅ T) :
    At e Z T := by
  have m := naturality e (a.hom ⊗ₘ b.hom)
  rw [show e.app (X ⊗ Y) = _ from h] at m
  exact m.equal ((naturality e a.hom).product (naturality e b.hom))

theorem At.unit {e : 𝟭 C ≅ F}
    (h : e.app (𝟙_ C) = Functor.Monoidal.εIso F) (X : C) : At e (𝟙_ C) X := by
  unfold At
  rw [h]
  exact (naturality e (λ_ X).inv).equal (Compatible.leftUnit _)

theorem At.flip [BraidedCategory C] {G : C ⥤ C} [G.Braided]
    {e : 𝟭 C ≅ G} (h : At e X Y) : At e Y X := by
  have m := naturality e (β_ X Y).hom
  rw [show e.app (X ⊗ Y) = _ from h] at m
  apply m.equal
  unfold Compatible
  rw [tensor_hom,tensor_hom,Category.assoc]
  simp only [Functor.id_obj]
  rw [Functor.LaxBraided.braided (F := G) X Y,BraidedCategory.braiding_naturality_assoc]

end CatLib.MonoidalComparison

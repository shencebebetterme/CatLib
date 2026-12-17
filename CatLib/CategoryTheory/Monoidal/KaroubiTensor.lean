/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:23:07 +08:00
-/
module

public import Mathlib.CategoryTheory.Idempotents.Karoubi
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-! # Tensor products in the Karoubi envelope

The tensor product of two summands is cut out by the tensor product of
their projectors. Keeping track of ambient representatives lets us check
each coherence equation directly in the original category.
-/

@[expose] public section
noncomputable section
namespace CatLib.KaroubiTensor
open CategoryTheory Idempotents MonoidalCategory
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] {P Q R S : Karoubi C}

/-- The map `f` is the restriction of the ambient arrow `a` to the
two summands, and `a` intertwines their idempotents. -/
structure Restricts (f : P ⟶ Q) (a : P.X ⟶ Q.X) : Prop where
  left : P.p ≫ a = f.f
  right : a ≫ Q.p = f.f

theorem self (f : P ⟶ Q) : Restricts f f.f := ⟨Karoubi.p_comp f, Karoubi.comp_p f⟩

theorem identity (P : Karoubi C) : Restricts (𝟙 P) (𝟙 P.X) :=
  ⟨Category.comp_id _, Category.id_comp _⟩

variable {f : P ⟶ Q} {a : P.X ⟶ Q.X}

theorem Restricts.comp {g : Q ⟶ R} {b : Q.X ⟶ R.X}
    (hf : Restricts f a) (hg : Restricts g b) : Restricts (f ≫ g) (a ≫ b) where
  left := by
    rw [← Category.assoc, hf.left, Karoubi.comp_f, ← hg.left, ← Category.assoc, Karoubi.comp_p]
  right := by
    rw [Category.assoc, hg.right, Karoubi.comp_f, ← hf.right, Category.assoc, Karoubi.p_comp]

theorem Restricts.eq {g : P ⟶ Q} {b : P.X ⟶ Q.X}
    (hf : Restricts f a) (hg : Restricts g b) (h : a = b) : f = g :=
  Karoubi.hom_ext _ _ (by rw [← hf.left, h, hg.left])

def restrict (P Q : Karoubi C) (a : P.X ⟶ Q.X) : P ⟶ Q :=
  ⟨P.p ≫ a ≫ Q.p, by simp only [Category.assoc, Q.idem, ← Category.assoc P.p P.p, P.idem]⟩

theorem restrict_spec (P Q : Karoubi C) (a : P.X ⟶ Q.X) (e : P.p ≫ a = a ≫ Q.p) :
    Restricts (restrict P Q a) a := by
  have h : P.p ≫ a = (restrict P Q a).f := by
    change _ = P.p ≫ a ≫ Q.p
    rw [← e, ← Category.assoc, P.idem]
  exact ⟨h,e.symm.trans h⟩

def restrictIso (P Q : Karoubi C) (e : P.X ≅ Q.X) (h : P.p ≫ e.hom = e.hom ≫ Q.p) :
    P ≅ Q :=
  let i := restrict_spec P Q e.hom h
  let j := restrict_spec Q P e.inv (by
    rw [← cancel_mono e.hom, Category.assoc, e.inv_hom_id, Category.comp_id,
      Category.assoc, h, e.inv_hom_id_assoc])
  ⟨_, _, (i.comp j).eq (identity P) e.hom_inv_id, (j.comp i).eq (identity Q) e.inv_hom_id⟩

variable [MonoidalCategory C]

def product (P Q : Karoubi C) : Karoubi C :=
  ⟨P.X ⊗ Q.X, P.p ⊗ₘ Q.p, by rw [tensorHom_comp_tensorHom, P.idem, Q.idem]⟩

def productMap (f : P ⟶ Q) (g : R ⟶ S) : product P R ⟶ product Q S :=
  ⟨f.f ⊗ₘ g.f, by
    change (P.p ⊗ₘ R.p) ≫ (f.f ⊗ₘ g.f) ≫ (Q.p ⊗ₘ S.p) = _
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, f.comm, g.comm]⟩

instance : MonoidalCategoryStruct (Karoubi C) where
  tensorObj := product
  tensorUnit := (toKaroubi C).obj (𝟙_ C)
  tensorHom := productMap
  whiskerLeft X _ _ g := productMap (𝟙 X) g
  whiskerRight f Y := productMap f (𝟙 Y)
  associator P Q R := restrictIso _ _ (α_ P.X Q.X R.X) (associator_naturality P.p Q.p R.p)
  leftUnitor P := restrictIso _ _ (λ_ P.X) (by
    change (𝟙 _ ⊗ₘ P.p) ≫ _ = _ ≫ P.p
    rw [id_tensorHom]; exact leftUnitor_naturality _)
  rightUnitor P := restrictIso _ _ (ρ_ P.X) (by
    change (P.p ⊗ₘ 𝟙 _) ≫ _ = _ ≫ P.p
    rw [tensorHom_id]; exact rightUnitor_naturality _)

theorem Restricts.tensor {g : R ⟶ S} {b : R.X ⟶ S.X}
    (hf : Restricts f a) (hg : Restricts g b) : Restricts (f ⊗ₘ g) (a ⊗ₘ b) where
  left := by
    change (P.p ⊗ₘ R.p) ≫ (a ⊗ₘ b) = f.f ⊗ₘ g.f
    rw [tensorHom_comp_tensorHom, hf.left, hg.left]
  right := by
    change (a ⊗ₘ b) ≫ (Q.p ⊗ₘ S.p) = f.f ⊗ₘ g.f
    rw [tensorHom_comp_tensorHom, hf.right, hg.right]

theorem assoc (P Q R : Karoubi C) :
    Restricts (α_ P Q R).hom (α_ P.X Q.X R.X).hom :=
  restrict_spec _ _ _ (associator_naturality P.p Q.p R.p)

theorem left (P : Karoubi C) : Restricts (λ_ P).hom (λ_ P.X).hom :=
  restrict_spec _ _ _ (by
    change (𝟙 _ ⊗ₘ P.p) ≫ _ = _ ≫ P.p
    rw [id_tensorHom]; exact leftUnitor_naturality _)

theorem right (P : Karoubi C) : Restricts (ρ_ P).hom (ρ_ P.X).hom :=
  restrict_spec _ _ _ (by
    change (P.p ⊗ₘ 𝟙 _) ≫ _ = _ ≫ P.p
    rw [tensorHom_id]; exact rightUnitor_naturality _)

instance : MonoidalCategory (Karoubi C) := MonoidalCategory.ofTensorHom
  (id_tensorHom_id := fun _ _ => rfl)
  (id_tensorHom := by intros; rfl) (tensorHom_id := by intros; rfl)
  (tensorHom_comp_tensorHom := fun f g h i => Karoubi.hom_ext _ _
    (tensorHom_comp_tensorHom f.f g.f h.f i.f))
  (associator_naturality := fun f g h =>
    ((((self f).tensor (self g)).tensor (self h)).comp (assoc _ _ _)).eq
      ((assoc _ _ _).comp ((self f).tensor ((self g).tensor (self h))))
      (associator_naturality _ _ _))
  (leftUnitor_naturality := fun f =>
    (((identity _).tensor (self f)).comp (left _)).eq ((left _).comp (self f))
      (by rw [id_tensorHom]; exact leftUnitor_naturality _))
  (rightUnitor_naturality := fun f =>
    (((self f).tensor (identity _)).comp (right _)).eq ((right _).comp (self f))
      (by rw [tensorHom_id]; exact rightUnitor_naturality _))
  (pentagon := fun W X Y Z =>
    (((assoc W X Y).tensor (identity Z)).comp
      ((assoc W (X ⊗ Y) Z).comp ((identity W).tensor (assoc X Y Z)))).eq
      ((assoc (W ⊗ X) Y Z).comp (assoc W X (Y ⊗ Z)))
      (by rw [tensorHom_id, id_tensorHom]; exact pentagon _ _ _ _))
  (triangle := fun X Y =>
    ((assoc X _ Y).comp ((identity X).tensor (left Y))).eq ((right X).tensor (identity Y))
      (by rw [id_tensorHom, tensorHom_id]; exact triangle _ _))

end CatLib.KaroubiTensor

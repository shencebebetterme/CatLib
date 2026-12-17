/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 07:15:01 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.StringDiagram.Connected

/-! # Lax and weak Yang–Baxter operators

McCurdy and Street, *What Separable Frobenius Monoidal Functors Preserve*,
equations (2.1)–(2.6). Both adjacent operators use the left bracketing.
-/

@[expose] public section
namespace CatLib.YangBaxter
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
variable {A : C}

abbrev Operator (A : C) := A ⊗ A ⟶ A ⊗ A
abbrev Triple (A : C) := (A ⊗ A) ⊗ A ⟶ (A ⊗ A) ⊗ A

def left (f : Operator A) : Triple A := f ▷ A
def right (f : Operator A) : Triple A := (α_ A A A).hom ≫ A ◁ f ≫ (α_ A A A).inv

def Lax (f : Operator A) : Prop := left f ≫ right f ≫ left f = right f ≫ left f ≫ right f

def Adjacent (f g : Operator A) : Prop := left f ≫ right g = right g ≫ left f

structure Weak (e f g : Operator A) : Prop where
  idem : e ≫ e = e
  lax : Lax f
  inverse_lax : Lax g
  ef : e ≫ f = f
  fe : f ≫ e = f
  eg : e ≫ g = g
  ge : g ≫ e = g
  fg : f ≫ g = e
  gf : g ≫ f = e
  ee_adj : Adjacent e e
  ef_adj : Adjacent e f
  fe_adj : Adjacent f e

theorem of_iso (f : Operator A) [IsIso f] (h : Lax f) : Weak (𝟙 _) f (inv f) where
  idem := Category.id_comp _
  lax := h
  inverse_lax := by
    unfold Lax left right at *
    have aux {X : C} (a b : X ⟶ X) [IsIso a] [IsIso b] (e : a = b) :
        inv a = inv b := (Iso.inv_eq_inv (asIso a) (asIso b)).mpr e
    have t := aux _ _ h
    simpa [Category.assoc] using t
  ef := Category.id_comp _
  fe := Category.comp_id _
  eg := Category.id_comp _
  ge := Category.comp_id _
  fg := IsIso.hom_inv_id _
  gf := IsIso.inv_hom_id _
  ee_adj := by simp [Adjacent,left,right]
  ef_adj := by simp [Adjacent,left,right]
  fe_adj := by simp [Adjacent,left,right]

variable (F : C ⥤ D) [F.LaxMonoidal] [F.OplaxMonoidal]

def image (f : Operator A) : Operator (F.obj A) := μ F A A ≫ F.map f ≫ δ F A A

theorem image_comp [IsSeparableFrobenius F] (f g : Operator A) :
    image F (f ≫ g) = image F f ≫ image F g := by
  simp only [image,Functor.map_comp,Category.assoc,IsSeparableFrobenius.separable_assoc]

end CatLib.YangBaxter

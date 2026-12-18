/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 08:31:21 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Basic

/-! # Universal families for centralizers

For a pair of functors A, B we represent families of maps A(Y) → B(Y) ⊗ N
natural in Y. Taking A(Y) = X ⊗ Y and B(Y) = T(Y) gives the centralizer
of T at X in Bruguières and Virelizier.
-/

@[expose] public section
noncomputable section
namespace CatLib.HopfDouble
open CategoryTheory MonoidalCategory Category
set_option backward.isDefEq.respectTransparency false
variable {D C : Type*} [Category* D] [Category* C] [MonoidalCategory C]

variable {A B : D ⥤ C} {W N K : C}

abbrev Family (A B : D ⥤ C) (N : C) := A ⟶ B ⋙ tensorRight N

def Family.post (p : Family A B W) (f : W ⟶ N) : Family A B N where
  app Y := p.app Y ≫ B.obj Y ◁ f
  naturality X Y g := by
    rw [← assoc,p.naturality,assoc]
    change p.app X ≫ B.map g ▷ W ≫ B.obj Y ◁ f = (_ ≫ _) ≫ B.map g ▷ N
    rw [assoc,whisker_exchange]

@[reassoc]
theorem Family.natural (p : Family A B W) {X Y : D} (g : X ⟶ Y) :
    A.map g ≫ p.app Y = p.app X ≫ B.map g ▷ W := p.naturality g

@[simp]
theorem Family.post_app (p : Family A B W) (f : W ⟶ N) (Y : D) :
    (p.post f).app Y = p.app Y ≫ B.obj Y ◁ f := rfl

theorem Family.post_comp (p : Family A B W) (f : W ⟶ N) (g : N ⟶ K) :
    (p.post f).post g = p.post (f ≫ g) := by ext; simp

structure Universal (A B : D ⥤ C) where
  obj : C
  part : Family A B obj
  bij (N : C) : Function.Bijective (part.post (N := N))

namespace Universal
variable (p : Universal A B)

def equiv (N : C) : (p.obj ⟶ N) ≃ Family A B N := Equiv.ofBijective _ (p.bij N)

def desc (d : Family A B N) := (p.equiv N).symm d

@[reassoc]
theorem fac (d : Family A B N) (Y : D) :
    p.part.app Y ≫ B.obj Y ◁ p.desc d = d.app Y :=
  congrArg (fun z : Family A B N => z.app Y) ((p.equiv N).apply_symm_apply d)

theorem hom_ext {f g : p.obj ⟶ N}
    (h : ∀ Y, p.part.app Y ≫ B.obj Y ◁ f = p.part.app Y ≫ B.obj Y ◁ g) :
    f = g := (p.bij N).injective (NatTrans.ext (funext h))

def iso (q : Universal A B) : p.obj ≅ q.obj where
  hom := p.desc q.part
  inv := q.desc p.part
  hom_inv_id := by apply p.hom_ext; intro Y; simp only [whiskerLeft_comp,p.fac_assoc,q.fac]; simp
  inv_hom_id := by apply q.hom_ext; intro Y; simp only [whiskerLeft_comp,q.fac_assoc,p.fac]; simp

def pre {A' : D ⥤ C} (e : A' ≅ A) : Universal A' B where
  obj := p.obj
  part := e.hom ≫ p.part
  bij N := by
    let q := (p.equiv N).trans (e.symm.homFromEquiv)
    suffices (Family.post (e.hom ≫ p.part) (N := N)) = q by rw [this]; exact q.bijective
    funext f
    ext Y
    exact assoc _ _ _

end Universal

abbrev Centralizer (T : C ⥤ C) := ∀ X : C, Universal (tensorLeft X) T

abbrev Relative (U : D ⥤ C) := ∀ X : C, Universal (U ⋙ tensorLeft X) U

end CatLib.HopfDouble

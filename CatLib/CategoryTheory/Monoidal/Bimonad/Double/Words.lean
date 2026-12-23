/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 16:58:45 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Iteration

/-! # The extended factorization property of the centralizer -/

@[expose] public section
noncomputable section
namespace CatLib.HopfDouble
open CategoryTheory MonoidalCategory Category
set_option backward.isDefEq.respectTransparency false
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
namespace Centralizer

/-- A tensor of inputs and its image, with the universal family represented by Z. -/
structure Word (Z : C ⥤ C) where
  D : Type u
  [cat : Category.{v} D]
  A : D ⥤ C
  B : D ⥤ C
  part (X : C) : Family (A ⋙ tensorLeft X) B (Z.obj X)
  natural {X Y : C} (f : X ⟶ Y) (d : D) :
    (part X).app d ≫ B.obj d ◁ Z.map f = f ▷ A.obj d ≫ (part Y).app d
  bij (X N : C) : Function.Bijective ((part X).post (N := N))

attribute [instance] Word.cat
attribute [reassoc] Word.natural

inductive EmptyWord : Type u
| nil

instance : Category.{v} EmptyWord.{u} where
  Hom _ _ := PUnit.{v+1}
  id _ := .unit
  comp _ _ := .unit

def empty (C : Type u) [Category.{v} C] [MonoidalCategory C] : Word (𝟭 C) where
  D := EmptyWord
  A := (Functor.const _).obj (𝟙_ C)
  B := (Functor.const _).obj (𝟙_ C)
  part X :=
    { app _ := (ρ_ X).hom ≫ (λ_ X).inv
      naturality _ _ _ := by
        change X ◁ 𝟙 (𝟙_ C) ≫ _ = _ ≫ 𝟙 (𝟙_ C) ▷ X
        simp }
  natural f _ := by
    change (_ ≫ _) ≫ (𝟙_ C) ◁ f = f ▷ (𝟙_ C) ≫ _
    monoidal
  bij X N := by
    constructor
    · intro f g e
      have h : ((ρ_ X).hom ≫ (λ_ X).inv) ≫ (𝟙_ C) ◁ f =
          ((ρ_ X).hom ≫ (λ_ X).inv) ≫ (𝟙_ C) ◁ g :=
        congrArg (fun p => NatTrans.app p EmptyWord.nil) e
      simpa using congrArg (fun a => (ρ_ X).inv ≫ a ≫ (λ_ N).hom) h
    · intro p
      refine ⟨(ρ_ X).inv ≫ p.app .nil ≫ (λ_ N).hom,?_⟩
      ext d
      cases d
      change ((ρ_ X).hom ≫ (λ_ X).inv) ≫ (𝟙_ C) ◁ _ = _
      rw [assoc,← leftUnitor_inv_naturality]
      simp

variable {T Z : C ⥤ C} (P : Centralizer T) [RightRigidCategory C]

def cons (w : Word Z) : Word (P.functor ⋙ Z) where
  D := C × w.D
  A := chain w.A
  B := target T w.B
  part X := P.attach X (w.part (P X).obj)
  bij X := (P.step X (A := w.A) (B := w.B)
    ⟨Z.obj (P X).obj,w.part _,w.bij _⟩).bij
  natural {X Y} f z := by
    obtain ⟨V,d⟩ := z
    dsimp only [attach,Functor.comp_map,functor]
    erw [assoc,assoc,assoc,assoc,← associator_inv_naturality_right,
      ← whiskerLeft_comp_assoc,w.natural,whiskerLeft_comp,assoc,
      ← associator_naturality_middle_assoc,← comp_whiskerRight_assoc,P.natural,
      comp_whiskerRight,assoc,associator_inv_naturality_left_assoc]
    rfl

def power : ℕ → C ⥤ C
  | 0 => 𝟭 C
  | n+1 => P.functor ⋙ power n

def words : (n : ℕ) → Word (P.power n)
  | 0 => empty C
  | n+1 => P.cons (words n)

variable {E : Type*} [Category* E] {K L : E ⥤ C}

omit [RightRigidCategory C] in
/-- Factorization with an arbitrary auxiliary category. Naturality in the
tensor inputs is built into each family, and h is naturality in E. -/
theorem Word.factor (w : Word Z)
    (p : ∀ X, Family (w.A ⋙ tensorLeft (K.obj X)) w.B (L.obj X))
    (h : ∀ {X Y} (f : X ⟶ Y) (d : w.D),
      K.map f ▷ w.A.obj d ≫ (p Y).app d = (p X).app d ≫ w.B.obj d ◁ L.map f) :
    ∃! r : K ⋙ Z ⟶ L, ∀ X, (w.part (K.obj X)).post (r.app X) = p X := by
  choose a ha using fun X => (w.bij (K.obj X) (L.obj X)).surjective (p X)
  have b (X) (d : w.D) : (w.part (K.obj X)).app d ≫ w.B.obj d ◁ a X = (p X).app d :=
    congrArg (fun z => NatTrans.app z d) (ha X)
  refine ⟨⟨a,?_⟩,ha,?_⟩
  · intro X Y f
    apply (w.bij _ _).injective
    ext d
    rw [Family.post_app,Family.post_app,Functor.comp_map,whiskerLeft_comp,
      whiskerLeft_comp,w.natural_assoc,b,h,← assoc,b]
  · intro r hr
    exact NatTrans.ext (funext fun X => (w.bij _ _).injective ((hr X).trans (ha X).symm))

/-- Bruguières–Virelizier, Lemma 5.4 for all n, including zero. -/
theorem factorization (n : ℕ)
    (p : ∀ X, Family ((P.words n).A ⋙ tensorLeft (K.obj X)) (P.words n).B (L.obj X))
    (h : ∀ {X Y} (f : X ⟶ Y) (d : (P.words n).D),
      K.map f ▷ (P.words n).A.obj d ≫ (p Y).app d =
        (p X).app d ≫ (P.words n).B.obj d ◁ L.map f) :
    ∃! r : K ⋙ P.power n ⟶ L, ∀ X, ((P.words n).part (K.obj X)).post (r.app X) = p X :=
  (P.words n).factor p h

end Centralizer
end CatLib.HopfDouble

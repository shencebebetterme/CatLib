/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 16:56:53 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Functoriality
public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Tensor

/-! # Iterating universal families one input at a time -/

@[expose] public section
noncomputable section
namespace CatLib.HopfDouble
open CategoryTheory MonoidalCategory Category
set_option backward.isDefEq.respectTransparency false
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
namespace Centralizer
variable {T : C ⥤ C} (P : Centralizer T)
variable [RightRigidCategory C] {D : Type*} [Category* D] {A B : D ⥤ C}
variable (X : C) {N : C}

abbrev chain (A : D ⥤ C) : C × D ⥤ C := (𝟭 C).prod A ⋙ tensor C
abbrev target (T : C ⥤ C) (B : D ⥤ C) : C × D ⥤ C := T.prod B ⋙ tensor C

abbrev More (T : C ⥤ C) (X : C) (A B : D ⥤ C) (N : C) :=
  Family (chain A ⋙ tensorLeft X) (target T B) N


omit [RightRigidCategory C] in
def first (p : More T X A B N) (d : D) :
    Family (tensorLeft X ⋙ tensorRight (A.obj d)) T (B.obj d ⊗ N) where
  app Y := (α_ X Y _).hom ≫ p.app (Y,d) ≫ (α_ (T.obj Y) (B.obj d) N).hom
  naturality Y Z f := by
    have e : X ◁ (f ⊗ₘ A.map (𝟙 d)) ≫ p.app (Z,d) =
        p.app (Y,d) ≫ (T.map f ⊗ₘ B.map (𝟙 d)) ▷ N := p.naturality (X := (Y,d)) (Y := (Z,d)) (f,𝟙 d)
    simp only [Functor.map_id,tensorHom_id] at e
    change (X ◁ f) ▷ _ ≫ _ ≫ _ = (_ ≫ _ ≫ _) ≫ T.map f ▷ _
    rw [associator_naturality_middle_assoc,← assoc (X ◁ _),e,assoc (p.app _),
      associator_naturality_left,assoc,assoc]

omit [RightRigidCategory C] in
theorem first_natural (p : More T X A B N) {d e : D} (g : d ⟶ e) (Y : C) :
    (X ⊗ Y) ◁ A.map g ≫ (first X p e).app Y =
      (first X p d).app Y ≫ T.obj Y ◁ (B.map g ▷ N) := by
  have h : X ◁ (𝟙 Y ⊗ₘ A.map g) ≫ p.app (Y,e) =
      p.app (Y,d) ≫ (T.map (𝟙 Y) ⊗ₘ B.map g) ▷ N := p.naturality (X := (Y,d)) (Y := (Y,e)) (𝟙 Y,g)
  simp only [Functor.map_id,id_tensorHom] at h
  dsimp only [first]
  rw [associator_naturality_right_assoc,← assoc (X ◁ _),h,
    assoc (p.app _),associator_naturality_middle,assoc,assoc]

omit [RightRigidCategory C] in
theorem first_injective {p q : More T X A B N}
    (h : ∀ d Y, (first X p d).app Y = (first X q d).app Y) : p = q := by
  ext ⟨Y,d⟩
  exact (cancel_mono (α_ (T.obj Y) (B.obj d) N).hom).mp
    ((cancel_epi (α_ X Y (A.obj d)).hom).mp (h d Y))

theorem tensor_ext {Y Z : C} {f g : (P X).obj ⊗ Y ⟶ Z}
    (h : ∀ A, (P X).part.app A ▷ Y ≫ (α_ _ _ _).hom ≫ T.obj A ◁ f =
      (P X).part.app A ▷ Y ≫ (α_ _ _ _).hom ≫ T.obj A ◁ g) : f = g := by
  apply ((P X).tensor Y).hom_ext
  intro A
  change (_ ▷ Y ≫ _) ≫ _ = (_ ▷ Y ≫ _) ≫ _
  rw [assoc,assoc,h]

def peel (p : More T X A B N) : Family (A ⋙ tensorLeft (P X).obj) B N where
  app d := ((P X).tensor (A.obj d)).desc (first X p d)
  naturality d e g := by
    apply P.tensor_ext X
    intro Y
    have t (d : D) : (P X).part.app Y ▷ A.obj d ≫ (α_ _ _ _).hom ≫
        T.obj Y ◁ ((P X).tensor (A.obj d)).desc (first X p d) =
        (first X p d).app Y :=
      (assoc _ _ _).symm.trans (((P X).tensor (A.obj d)).fac _ Y)
    change _ ≫ _ ≫ _ ◁ ((P X).obj ◁ A.map g ≫ _) = _ ≫ _ ≫ _ ◁ (_ ≫ B.map g ▷ N)
    rw [whiskerLeft_comp,whiskerLeft_comp,← associator_naturality_right_assoc]
    erw [← whisker_exchange_assoc,t,first_natural]
    exact (congrArg (· ≫ T.obj Y ◁ (B.map g ▷ N)) (t d)).symm.trans (by simp [assoc])

@[reassoc]
theorem peel_spec (p : More T X A B N) (d : D) (Y : C) :
    (P X).part.app Y ▷ A.obj d ≫ (α_ _ _ _).hom ≫ T.obj Y ◁ (P.peel X p).app d =
      (first X p d).app Y :=
  (assoc _ _ _).symm.trans (((P X).tensor (A.obj d)).fac _ Y)

omit [RightRigidCategory C] in
def attach (q : Family (A ⋙ tensorLeft (P X).obj) B N) : More T X A B N where
  app z := (α_ X z.1 (A.obj z.2)).inv ≫ (P X).part.app z.1 ▷ A.obj z.2 ≫
    (α_ (T.obj z.1) (P X).obj _).hom ≫ T.obj z.1 ◁ q.app z.2 ≫
      (α_ (T.obj z.1) (B.obj z.2) N).inv
  naturality z w h := by
    obtain ⟨Y,d⟩ := z
    obtain ⟨Z,e⟩ := w
    obtain ⟨f,g⟩ := h
    have t : (P X).obj ◁ A.map g ≫ q.app e = q.app d ≫ B.map g ▷ N := q.naturality g
    change X ◁ (f ⊗ₘ A.map g) ≫ (α_ X Z _).inv ≫ (P X).part.app Z ▷ A.obj e ≫
      (α_ (T.obj Z) (P X).obj _).hom ≫ T.obj Z ◁ q.app e ≫ (α_ (T.obj Z) (B.obj e) N).inv =
        (_ ≫ _ ≫ _ ≫ _ ≫ _) ≫ (T.map f ⊗ₘ B.map g) ▷ N
    simp only [tensorHom_def,whiskerLeft_comp,comp_whiskerRight,assoc]
    rw [associator_inv_naturality_right_assoc,associator_inv_naturality_middle_assoc]
    erw [whisker_exchange_assoc,← comp_whiskerRight_assoc,P.part_nat,
      comp_whiskerRight,assoc,associator_naturality_right_assoc]
    rw [← whiskerLeft_comp_assoc,t,whiskerLeft_comp,assoc,
      associator_naturality_left_assoc,← whisker_exchange_assoc]
    erw [associator_inv_naturality_middle,associator_inv_naturality_left_assoc]

omit [RightRigidCategory C] in
theorem first_attach (q : Family (A ⋙ tensorLeft (P X).obj) B N) (d : D) (Y : C) :
    (first X (P.attach X q) d).app Y =
      (P X).part.app Y ▷ A.obj d ≫ (α_ _ _ _).hom ≫ T.obj Y ◁ q.app d := by
  simp [first,attach]

theorem peel_attach (q : Family (A ⋙ tensorLeft (P X).obj) B N) :
    P.peel X (P.attach X q) = q := by
  ext d
  apply P.tensor_ext X
  intro Y
  rw [P.peel_spec,P.first_attach]

theorem attach_peel (p : More T X A B N) : P.attach X (P.peel X p) = p :=
  first_injective X fun d Y => (P.first_attach X _ d Y).trans (P.peel_spec X p d Y)

omit [RightRigidCategory C] in
theorem attach_post (q : Family (A ⋙ tensorLeft (P X).obj) B N) {W : C} (f : N ⟶ W) :
    P.attach X (q.post f) = (P.attach X q).post f := by
  ext ⟨Y,d⟩
  simp only [attach,Family.post_app,whiskerLeft_comp,assoc]
  rw [associator_inv_naturality_right]
  rfl

def step (Q : Universal (A ⋙ tensorLeft (P X).obj) B) :
    Universal (chain A ⋙ tensorLeft X) (target T B) where
  obj := Q.obj
  part := P.attach X Q.part
  bij N := by
    constructor
    · intro f g h
      apply (Q.bij _).injective
      have e := congrArg (P.peel X (A := A) (B := B) (N := N)) h
      rwa [← P.attach_post,← P.attach_post,P.peel_attach,P.peel_attach] at e
    · intro p
      obtain ⟨f,h⟩ := (Q.bij N).surjective (P.peel X p)
      exact ⟨f,by rw [← P.attach_post,h,P.attach_peel]⟩

end Centralizer
end CatLib.HopfDouble

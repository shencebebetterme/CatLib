/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TwoCategory.Gray.TensorActions

@[expose] public section
set_option backward.isDefEq.respectTransparency false
/-! # The inverse interchanger isomorphisms of a Gray monoid -/

namespace CategoryTheory.Bicategory.TensorActions

universe w v u

section Transport

variable {B : Type u} [Bicategory.{w, v} B]

/-- Functors into categories of 1-morphisms which are equal over equalities of objects have
equal values on objects. -/
theorem obj_heq_of_heq {C : Type*} [Category C] {X X' Y Y' : B} (hX : X = X') (hY : Y = Y')
    {F : C ⥤ (X ⟶ Y)} {G : C ⥤ (X' ⟶ Y')} (h : HEq F G) (c : C) : HEq (F.obj c) (G.obj c) := by
  subst hX hY
  rw [eq_of_heq h]

/-- Functors into categories of 1-morphisms which are equal over equalities of objects have
equal values on morphisms. -/
theorem map_heq_of_heq {C : Type*} [Category C] {X X' Y Y' : B} (hX : X = X') (hY : Y = Y')
    {F : C ⥤ (X ⟶ Y)} {G : C ⥤ (X' ⟶ Y')} (h : HEq F G) {c c' : C} (α : c ⟶ c') :
    HEq (F.map α) (G.map α) := by
  subst hX hY
  rw [eq_of_heq h]

/-- Composites of 1-morphisms which are equal over equalities of objects are equal. -/
theorem comp_heq_comp {X X' Y Y' Z Z' : B} (hX : X = X') (hY : Y = Y') (hZ : Z = Z')
    {f : X ⟶ Y} {f' : X' ⟶ Y'} {g : Y ⟶ Z} {g' : Y' ⟶ Z'} (hf : HEq f f') (hg : HEq g g') :
    HEq (f ≫ g) (f' ≫ g') := by
  subst hX hY hZ
  rw [eq_of_heq hf, eq_of_heq hg]

/-- 2-isomorphisms whose 2-morphisms are equal over equalities of objects and of 1-morphisms
have equal inverses. -/
theorem inv_heq_of_hom_heq {X X' Y Y' : B} (hX : X = X') (hY : Y = Y') {f g : X ⟶ Y}
    {f' g' : X' ⟶ Y'} (hf : HEq f f') (hg : HEq g g') (e : f ≅ g) (e' : f' ≅ g')
    (h : HEq e.hom e'.hom) : HEq e.inv e'.inv := by
  subst hX hY
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg
  obtain rfl : e = e' := Iso.ext (eq_of_heq h)
  rfl

variable [Bicategory.Strict B]

/-- In a strict bicategory let `φ` be an invertible 2-morphism from `u ≫ l` to `l ≫ u'`, where
`u` and `u'` are identity 1-morphisms.  If the 2-morphism from `(u ≫ u) ≫ l` to
`l ≫ (u' ≫ u')` pasted from two copies of `φ` is `φ` again, then `φ` is an identity
2-morphism. -/
theorem eq_eqToHom_of_pasting_left {X Y : B} {u : X ⟶ X} {u' : Y ⟶ Y} {l : X ⟶ Y}
    (hu : u = 𝟙 X) (hu' : u' = 𝟙 Y) (φ : u ≫ l ≅ l ≫ u')
    (h₁ : (u ≫ u) ≫ l = u ≫ l) (h₂ : l ≫ u' = l ≫ u' ≫ u')
    (h : eqToHom h₁ ≫ φ.hom ≫ eqToHom h₂ =
      (α_ u u l).hom ≫ (u ◁ φ.hom) ≫ (α_ u l u').inv ≫ (φ.hom ▷ u') ≫ (α_ l u' u').hom) :
    φ.hom = eqToHom (by rw [hu, hu', Strict.id_comp, Strict.comp_id]) := by
  subst hu hu'
  simp only [id_whiskerLeft, whiskerRight_id, Strict.leftUnitor_eqToIso,
    Strict.rightUnitor_eqToIso, Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
    Category.assoc, eqToHom_trans, eqToHom_trans_assoc] at h
  have h' := congrArg (fun t => eqToHom h₁.symm ≫ t ≫ eqToHom h₂.symm) h
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.comp_id,
    Category.id_comp] at h'
  have h'' := (cancel_epi φ.hom).1 ((Category.comp_id φ.hom).trans h')
  rw [← cancel_epi (eqToHom (show l ≫ 𝟙 Y = 𝟙 X ≫ l by rw [Strict.id_comp, Strict.comp_id])),
    ← h'', eqToHom_trans, eqToHom_refl]

/-- In a strict bicategory let `φ` be an invertible 2-morphism from `r ≫ u'` to `u ≫ r`, where
`u` and `u'` are identity 1-morphisms.  If the 2-morphism from `r ≫ (u' ≫ u')` to
`(u ≫ u) ≫ r` pasted from two copies of `φ` is `φ` again, then `φ` is an identity
2-morphism. -/
theorem eq_eqToHom_of_pasting_right {X Y : B} {u : X ⟶ X} {u' : Y ⟶ Y} {r : X ⟶ Y}
    (hu : u = 𝟙 X) (hu' : u' = 𝟙 Y) (φ : r ≫ u' ≅ u ≫ r)
    (h₁ : r ≫ u' ≫ u' = r ≫ u') (h₂ : u ≫ r = (u ≫ u) ≫ r)
    (h : eqToHom h₁ ≫ φ.hom ≫ eqToHom h₂ =
      (α_ r u' u').inv ≫ (φ.hom ▷ u') ≫ (α_ u r u').hom ≫ (u ◁ φ.hom) ≫ (α_ u u r).inv) :
    φ.hom = eqToHom (by rw [hu, hu', Strict.id_comp, Strict.comp_id]) := by
  subst hu hu'
  simp only [id_whiskerLeft, whiskerRight_id, Strict.leftUnitor_eqToIso,
    Strict.rightUnitor_eqToIso, Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
    Category.assoc, eqToHom_trans, eqToHom_trans_assoc] at h
  have h' := congrArg (fun t => eqToHom h₁.symm ≫ t ≫ eqToHom h₂.symm) h
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.comp_id,
    Category.id_comp] at h'
  have h'' := (cancel_epi φ.hom).1 ((Category.comp_id φ.hom).trans h')
  rw [← cancel_epi (eqToHom (show 𝟙 X ≫ r = r ≫ 𝟙 Y by rw [Strict.id_comp, Strict.comp_id])),
    ← h'', eqToHom_trans, eqToHom_refl]

end Transport


variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] (M : TensorActions B)

/-- The interchanger isomorphisms of equal 1-morphisms on the left agree. -/
theorem interchanger_hom_congr_left {a a' b b' : B} {f f' : a ⟶ a'} (h : f = f') (g : b ⟶ b') :
    (M.interchanger f g).hom =
      eqToHom (by rw [h]) ≫ (M.interchanger f' g).hom ≫ eqToHom (by rw [h]) := by
  subst h
  simp

/-- The interchanger isomorphisms of equal 1-morphisms on the right agree. -/
theorem interchanger_hom_congr_right {a a' b b' : B} (f : a ⟶ a') {g g' : b ⟶ b'} (h : g = g') :
    (M.interchanger f g).hom =
      eqToHom (by rw [h]) ≫ (M.interchanger f g').hom ≫ eqToHom (by rw [h]) := by
  subst h
  simp

/-- The interchanger isomorphism of an identity 1-morphism with any 1-morphism is an identity
2-morphism. -/
theorem interchanger_id_left (a : B) {b b' : B} (g : b ⟶ b') :
    (M.interchanger (𝟙 a) g).hom = eqToHom (by
      rw [M.tensorRight_id, M.tensorRight_id, Strict.id_comp, Strict.comp_id]) := by
  have h₁ : ((M.tensorRight b).obj (𝟙 a) ≫ (M.tensorRight b).obj (𝟙 a)) ≫ (M.tensorLeft a).obj g =
      (M.tensorRight b).obj (𝟙 a) ≫ (M.tensorLeft a).obj g := by
    rw [M.tensorRight_id, Strict.id_comp]
  have h₂ : (M.tensorLeft a).obj g ≫ (M.tensorRight b').obj (𝟙 a) =
      (M.tensorLeft a).obj g ≫ (M.tensorRight b').obj (𝟙 a) ≫ (M.tensorRight b').obj (𝟙 a) := by
    rw [M.tensorRight_id, Strict.id_comp]
  refine eq_eqToHom_of_pasting_left (M.tensorRight_id b a) (M.tensorRight_id b' a)
    (M.interchanger (𝟙 a) g) h₁ h₂ ?_
  have h := M.interchanger_comp_left (𝟙 a) (𝟙 a) g
  rw [M.interchanger_hom_congr_left (Strict.id_comp (𝟙 a)) g] at h
  have h' := congrArg (fun t => eqToHom (by rw [M.tensorRight_comp]) ≫ t ≫
    eqToHom (by rw [M.tensorRight_comp])) h
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.comp_id,
    Category.id_comp] at h'
  exact h'

/-- The interchanger isomorphism of any 1-morphism with an identity 1-morphism is an identity
2-morphism. -/
theorem interchanger_id_right {a a' : B} (f : a ⟶ a') (b : B) :
    (M.interchanger f (𝟙 b)).hom = eqToHom (by
      rw [M.tensorLeft_id, M.tensorLeft_id, Strict.id_comp, Strict.comp_id]) := by
  have h₁ : (M.tensorRight b).obj f ≫ (M.tensorLeft a').obj (𝟙 b) ≫ (M.tensorLeft a').obj (𝟙 b) =
      (M.tensorRight b).obj f ≫ (M.tensorLeft a').obj (𝟙 b) := by
    rw [M.tensorLeft_id, Strict.id_comp]
  have h₂ : (M.tensorLeft a).obj (𝟙 b) ≫ (M.tensorRight b).obj f =
      ((M.tensorLeft a).obj (𝟙 b) ≫ (M.tensorLeft a).obj (𝟙 b)) ≫ (M.tensorRight b).obj f := by
    simp only [M.tensorLeft_id, Strict.id_comp]
  refine eq_eqToHom_of_pasting_right (M.tensorLeft_id a b) (M.tensorLeft_id a' b)
    (M.interchanger f (𝟙 b)) h₁ h₂ ?_
  have h := M.interchanger_comp_right f (𝟙 b) (𝟙 b)
  rw [M.interchanger_hom_congr_right f (Strict.id_comp (𝟙 b))] at h
  have h' := congrArg (fun t => eqToHom (by rw [M.tensorLeft_comp]) ≫ t ≫
    eqToHom (by rw [M.tensorLeft_comp])) h
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.comp_id,
    Category.id_comp] at h'
  exact h'

end CategoryTheory.Bicategory.TensorActions

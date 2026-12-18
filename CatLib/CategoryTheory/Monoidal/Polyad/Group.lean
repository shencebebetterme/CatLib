/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 14:41:42 +08:00
-/
module

public import Mathlib.CategoryTheory.SingleObj
public import CatLib.CategoryTheory.Monoidal.Polyad.Tensor
public import CatLib.TensorCategory.Equivariantization.Coherence

/-! # Group actions from action-type polyads -/

@[expose] public section
noncomputable section
namespace CatLib.Polyad.ActionType
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
variable {G C : Type*} [Group G] [Category* C]
    {T : Polyad (fun _ : SingleObj G => C)} (t : T.ActionType)
local notation "⋆" => SingleObj.star G

abbrev arrow (T : Polyad (fun _ : SingleObj G => C)) (g : G) : C ⥤ C :=
  T.F (i := ⋆) (j := ⋆) g

abbrev cmp (T : Polyad (fun _ : SingleObj G => C)) (a b : G) {c : G} (p : a*b = c) :
    arrow T b ⋙ arrow T a ⟶ arrow T c := T.mul a b (c := c) p

def iso (a b : G) : arrow T b ⋙ arrow T a ≅ arrow T (a*b) :=
  let _ : ∀ X, IsIso ((cmp T a b rfl).app X) := t.2 a b rfl
  let _ := NatIso.isIso_of_isIso_app (cmp T a b rfl)
  asIso (cmp T a b rfl)

def unitIso : arrow T 1 ≅ 𝟭 C :=
  let _ := t.1 ⋆
  let _ := NatIso.isIso_of_isIso_app (T.unit ⋆)
  (asIso (T.unit ⋆)).symm

include t

theorem cmp_transport (a b : G) {c : G} (p : a*b = c) (X : C) :
    (cmp T a b p).app X = (t.iso a b).hom.app X ≫
      eqToHom (congrArg (fun g => (arrow T g).obj X) p) := by
  subst c
  exact (Category.comp_id ((cmp T a b rfl).app X)).symm

theorem unit_left (a : G) (X : C) :
    (cmp T 1 a (one_mul a)).app X = t.unitIso.hom.app ((arrow T a).obj X) := by
  apply (cancel_epi (t.unitIso.inv.app ((arrow T a).obj X))).mp
  exact (T.left (i := ⋆) (j := ⋆) a X).trans (t.unitIso.inv_hom_id_app _).symm

theorem unit_right (a : G) (X : C) :
    (cmp T a 1 (mul_one a)).app X = (arrow T a).map (t.unitIso.hom.app X) := by
  apply (cancel_epi ((arrow T a).map (t.unitIso.inv.app X))).mp
  rw [← Functor.map_comp,t.unitIso.inv_hom_id_app,CategoryTheory.Functor.map_id]
  exact T.right (i := ⋆) (j := ⋆) a X

theorem associator_inv (a b c : G) (X : C) :
    eqToHom (congrArg (fun g => (arrow T g).obj X) (mul_assoc a b c)) ≫
      (t.iso a (b*c)).inv.app X ≫ (arrow T a).map ((t.iso b c).inv.app X) =
    (t.iso (a*b) c).inv.app X ≫ (t.iso a b).inv.app ((arrow T c).obj X) := by
  have eq : (arrow T a).map ((t.iso b c).hom.app X) ≫ (t.iso a (b*c)).hom.app X =
      (t.iso a b).hom.app ((arrow T c).obj X) ≫ (cmp T (a*b) c (mul_assoc a b c)).app X :=
    T.assoc (i := ⋆) (j := ⋆) (k := ⋆) (l := ⋆) a b c rfl rfl rfl (mul_assoc a b c) X
  rw [t.cmp_transport] at eq
  apply (cancel_epi ((t.iso a b).hom.app ((arrow T c).obj X) ≫ (t.iso (a*b) c).hom.app X)).mp
  rw [Category.assoc,← Category.assoc ((t.iso (a*b) c).hom.app X),
    ← Category.assoc,← eq]
  simp only [Category.assoc,Iso.hom_inv_id_app_assoc,Iso.hom_inv_id_app,← Functor.map_comp]
  exact (arrow T a).map_id _

set_option maxHeartbeats 600000 in
/-- Turn an action-type group polyad into a coherent group action. -/
@[instance_reducible] def action : CategoricalGroupAction G C where
  actionObj a X := (arrow T a.as).obj X
  actionHomLeft f X := eqToHom (congrArg (fun g => (arrow T g).obj X) (Discrete.eq_of_hom f))
  actionHomRight a {_ _} f := (arrow T a.as).map f
  actionAssocIso a b X := ((t.iso a.as b.as).app X).symm
  actionUnitIso X := t.unitIso.app X
  actionHom_def _ _ := rfl
  actionHomRight_id a X := (arrow T a.as).map_id X
  id_actionHomLeft _ _ := rfl
  actionHom_comp := by
    rintro ⟨a⟩ ⟨b⟩ ⟨c⟩ _ _ _ i j f g
    obtain rfl : a = b := Discrete.eq_of_hom i
    obtain rfl : a = c := Discrete.eq_of_hom j
    change 𝟙 _ ≫ (arrow T a).map (f ≫ g) = (𝟙 _ ≫ _) ≫ 𝟙 _ ≫ _
    simp
  actionAssocIso_hom_naturality := by
    rintro ⟨a⟩ ⟨a'⟩ ⟨b⟩ ⟨b'⟩ X Y i j f
    obtain rfl : a = a' := Discrete.eq_of_hom i
    obtain rfl : b = b' := Discrete.eq_of_hom j
    change (𝟙 _ ≫ (arrow T (a*b)).map f) ≫ _ =
      _ ≫ 𝟙 _ ≫ (arrow T a).map (𝟙 _ ≫ (arrow T b).map f)
    simp only [Category.id_comp]
    exact (t.iso a b).inv.naturality f
  actionUnitIso_hom_naturality f := (t.unitIso.hom.naturality f).symm
  whiskerLeft_actionHomLeft := by
    rintro ⟨a⟩ ⟨b⟩ ⟨b'⟩ i X
    obtain rfl : b = b' := Discrete.eq_of_hom i
    change 𝟙 _ = (t.iso a b).inv.app X ≫ (arrow T a).map (𝟙 _) ≫ (t.iso a b).hom.app X
    simp
  whiskerRight_actionHomLeft := by
    rintro ⟨a⟩ ⟨a'⟩ ⟨b⟩ i X
    obtain rfl : a = a' := Discrete.eq_of_hom i
    change 𝟙 _ = (t.iso a b).inv.app X ≫ 𝟙 _ ≫ (t.iso a b).hom.app X
    simp
  associator_actionHom a b c X := t.associator_inv a.as b.as c.as X
  leftUnitor_actionHom a X := by
    have eq := t.unit_left a.as X
    rw [t.cmp_transport] at eq
    change _ = (t.iso 1 a.as).inv.app X ≫ t.unitIso.hom.app ((arrow T a.as).obj X)
    rw [← eq, Iso.inv_hom_id_app_assoc]
  rightUnitor_actionHom a X := by
    have eq := t.unit_right a.as X
    rw [t.cmp_transport] at eq
    change _ = (t.iso a.as 1).inv.app X ≫ (arrow T a.as).map (t.unitIso.hom.app X)
    rw [← eq, Iso.inv_hom_id_app_assoc]

end CatLib.Polyad.ActionType

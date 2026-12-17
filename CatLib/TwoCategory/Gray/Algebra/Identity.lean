/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:01:44 +08:00
-/
module

public import CatLib.TwoCategory.Gray.Algebra.Unit
public import CatLib.TwoCategory.Gray.Algebra.Morphism

/-! # Identity algebra maps

For the identity algebra map the comparison cells are transports.
The source and target algebra may have arbitrary associator and
unitors. We remove the identity comparisons from each path and
compare the remaining cell using strictness of the ambient 2-category.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Gray
open CategoryTheory Bicategory Pasting
set_option backward.isDefEq.respectTransparency false

namespace IsIdentity

variable {C : Type*} [Category* C] {U V W : C}

/-- Composing with an identity transport changes only the source. -/
theorem dropFirst {e : U ≅ V} (h : IsIdentity e) (a : V ≅ W) : HEq (e ≪≫ a) a := by
  obtain ⟨rfl, rfl⟩ := h
  exact heq_of_eq (Iso.ext (Category.id_comp _))

/-- Composing with an identity transport changes only the target. -/
theorem dropLast {e : V ≅ W} (h : IsIdentity e) (a : U ≅ V) : HEq (a ≪≫ e) a := by
  obtain ⟨rfl, rfl⟩ := h
  exact heq_of_eq (Iso.ext (Category.comp_id _))

variable {B : Type*} [Bicategory B] [Strict B] {X Y A A' D : B} {s t : X ⟶ Y}

theorem left_id (a : s ≅ t) (f : X ⟶ X) (h : f = 𝟙 X) :
    HEq (whiskerLeftIso f a) a := by
  subst f
  have e : whiskerLeftIso (𝟙 X) a = (λ_ s) ≪≫ a ≪≫ (λ_ t).symm :=
    Iso.ext (id_whiskerLeft _)
  rw [e, Strict.leftUnitor_eqToIso, Strict.leftUnitor_eqToIso]
  exact ((transport _).dropFirst _).trans ((transport _).symm.dropLast _)

theorem right_id (a : s ≅ t) : HEq (whiskerRightIso a (𝟙 Y)) a := by
  have e : whiskerRightIso a (𝟙 Y) = (ρ_ s) ≪≫ a ≪≫ (ρ_ t).symm :=
    Iso.ext (whiskerRight_id _)
  rw [e, Strict.rightUnitor_eqToIso, Strict.rightUnitor_eqToIso]
  exact ((transport _).dropFirst _).trans ((transport _).symm.dropLast _)

theorem pre_id (a : s ≅ t) {u v : X ⟶ Y} {p : u = 𝟙 X ≫ s} {q : v = 𝟙 X ≫ t} :
    HEq (pre (𝟙 X) a p q) a :=
  ((transport p).dropFirst _).trans (((transport q.symm).dropLast _).trans (left_id a _ rfl))

theorem post_id (a : s ≅ t) {u v : X ⟶ Y} {p : u = s ≫ 𝟙 Y} {q : v = t ≫ 𝟙 Y} :
    HEq (post a (𝟙 Y) p q) a :=
  ((transport p).dropFirst _).trans (((transport q.symm).dropLast _).trans (right_id a))

variable (G : MonoidStructure B)

theorem slot₁_id {v : A ⟶ A'} {f : A' ⟶ D} {w : A ⟶ X} {k : X ⟶ D}
    {e : v ≫ f ≅ w ≫ k} (he : IsIdentity e) (Y : B) :
    IsIdentity (slot₁ G e (𝟙 Y)) :=
  (G.cubical.snd v (𝟙 Y) f).symm.trans ((transport _).trans
    (((he.prod (show IsIdentity (Iso.refl (𝟙 Y)) from ⟨rfl, rfl⟩)).map G.tensor).trans
      ((transport _).trans (G.cubical.snd w (𝟙 Y) k))))

theorem slot₂_id {v : A ⟶ A'} {f : A' ⟶ D} {w : A ⟶ X} {k : X ⟶ D}
    {e : v ≫ f ≅ w ≫ k} (he : IsIdentity e) (Y : B) :
    IsIdentity (slot₂ G (𝟙 Y) e) :=
  (G.cubical.fst v (𝟙 Y) f).symm.trans ((transport _).trans
    ((((show IsIdentity (Iso.refl (𝟙 Y)) from ⟨rfl, rfl⟩).prod he).map G.tensor).trans
      ((transport _).trans (G.cubical.fst w (𝟙 Y) k))))

variable {G} {m : G.obj A A ⟶ A} {i : G.unit ⟶ A} {r : G.obj A X ⟶ X}
  {u : m ≫ 𝟙 A ≅ G.map (𝟙 A) (𝟙 A) ≫ m} {e : i ≫ 𝟙 A ≅ i}
  {v : r ≫ 𝟙 X ≅ G.map (𝟙 A) (𝟙 X) ≫ r}

/-- Identity comparisons respect any action associator. -/
theorem map_assoc (hu : IsIdentity u) (hv : IsIdentity v) (a : Assoc G m r) :
    sourceAssoc G a v = targetAssoc G u v a := by
  have last : IsIdentity (acrossLast G v) := (slot₂_id G hv A).precompose
  have lhs : HEq (sourceAssoc G a v) a :=
    (((hv.left _).trans last.postcompose).dropLast _).trans (post_id a)
  have rhs : HEq (targetAssoc G u v a) a :=
    ((hv.left _).dropFirst _).trans (((slot₁_id G hu X).postcompose.dropFirst _).trans
      (left_id a _ (by rw [G.map_id_id, G.map_id_id])))
  exact eq_of_heq (lhs.trans rhs.symm)

/-- Identity comparisons respect any action unitor. -/
theorem map_left (he : IsIdentity e) (hv : IsIdentity v) (l : Left G i r) :
    sourceUnit l (𝟙 X) = targetLeft G e v l := by
  have h : IsIdentity (acrossLeft G e (𝟙 X)) :=
    (slot₁_id G (he.trans (transport (Category.id_comp i).symm)) X).precompose
  have rhs : HEq (targetLeft G e v l) l :=
    ((hv.left _).dropFirst _).trans ((h.postcompose.dropFirst _).trans (pre_id l))
  exact eq_of_heq ((post_id l).trans rhs.symm)

/-- Identity comparisons respect the right unitor. -/
theorem map_right (he : IsIdentity e) (hu : IsIdentity u) (l : Right G m i) :
    sourceUnit l (𝟙 A) = targetRight G e u l := by
  have h : IsIdentity (acrossRight G e (𝟙 A)) :=
    (slot₂_id G (he.trans (transport (Category.id_comp i).symm)) A).precompose
  have rhs : HEq (targetRight G e u l) l :=
    ((hu.left _).dropFirst _).trans ((h.postcompose.dropFirst _).trans (pre_id l))
  exact eq_of_heq ((post_id l).trans rhs.symm)

end IsIdentity

namespace Algebra
variable {B : Type*} [Bicategory B] [Strict B] {G : MonoidStructure B} {A X Y : B}

/-- The identity strong algebra map with underlying 1-cell `𝟙 A`. -/
def id (S : Algebra G A) : S.Hom S where
  hom := 𝟙 A
  mul := eqToIso (by rw [G.map_id_id, Category.id_comp, Category.comp_id])
  one := eqToIso (Category.comp_id _)
  assoc := IsIdentity.map_assoc (.transport _) (.transport _) _
  left := IsIdentity.map_left (.transport _) (.transport _) _
  right := IsIdentity.map_right (.transport _) (.transport _) _

variable {S : Algebra G A}

/-- A module map for a fixed algebra is a map over its identity. -/
abbrev LeftModule.Map (M : S.LeftModule X) (N : S.LeftModule Y) := M.Hom S.id N

/-- Every internal left module admits the identity module map. -/
def LeftModule.id (M : S.LeftModule X) : M.Map M where
  hom := 𝟙 X
  act := eqToIso (by
    change M.act ≫ 𝟙 X = G.map (𝟙 A) (𝟙 X) ≫ M.act
    rw [G.map_id_id, Category.id_comp, Category.comp_id])
  assoc := IsIdentity.map_assoc (.transport _) (.transport _) _
  left := IsIdentity.map_left (.transport _) (.transport _) _

end Algebra
end CatLib.TwoCategory.Gray

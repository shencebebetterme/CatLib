/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 22:01:40 +08:00
-/
module

public import CatLib.FusionCategory.Braid.Tower.Comparison
public import CatLib.FusionCategory.Braid.Tower.Blocks

/-! # Transport of paired endomorphisms along changes of parentheses -/

@[expose] public section
noncomputable section
namespace CatLib.BraidTower
open CategoryTheory Category MonoidalCategory Limits FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
variable {C : Type*} [Category.{0} C] [FusionCategory ℂ C]
local notation "L" => SimpleClass C
variable {X Y Z : C}
open MonoidalLinear MonoidalPreadditive ArtinBraid BraidedCategory
variable {p : Parameters} {σ : Shape}

variable {D : Type*} [Category.{0} D] [FusionCategory ℂ D]
    {X' Y' Z' : D} [Simple X] [Simple X'] {s : LocalRule p X σ} {t : LocalRule p X' σ}
open LocalRule
open TensorLink
variable {n : ℕ}
variable {A B H I : C} {A' B' H' I' : D}

structure Place (X : C) (X' : D) (A : C) (A' : D) where
  length : ℕ
  left : tower X length ≅ A
  right : tower X' length ≅ A'

def Place.next (P : Place X X' Z Z') : Place X X' (Z ⊗ X) (Z' ⊗ X') :=
  ⟨P.length+1,whiskerRightIso P.left X,whiskerRightIso P.right X'⟩

def Matched (s : LocalRule p X σ) (t : LocalRule p X' σ) (P : Place X X' A A') (Q : Place X X' B B')
    (f : A ⟶ B) (g : A' ⟶ B') : Prop :=
  ∃ e : Q.length = P.length, Both s t P.length
    (P.left.hom ≫ f ≫ Q.left.inv ≫ eqToHom (congrArg (tower X) e))
    (P.right.hom ≫ g ≫ Q.right.inv ≫ eqToHom (congrArg (tower X') e))

namespace Matched
variable {P : Place X X' A A'} {Q : Place X X' B B'} {R : Place X X' H H'}
    {f : A ⟶ B} {f' : A' ⟶ B'} {g : B ⟶ H} {g' : B' ⟶ H'}

theorem same :
    Matched s t P P (f:=𝟙 A) (g:=𝟙 A') := by
  refine ⟨rfl,?_⟩
  simp only [eqToHom_refl,id_comp,comp_id,Iso.hom_inv_id]
  exact (Both.joint s t _).id

theorem self_iff {f : A ⟶ A} {g : A' ⟶ A'} :
    Matched s t P P f g ↔ Both s t P.length
      (P.left.hom ≫ f ≫ P.left.inv) (P.right.hom ≫ g ≫ P.right.inv) := by
  simp only [Matched,eqToHom_refl,comp_id,exists_prop,eq_self,true_and]

theorem comp (u : Matched s t P Q f f') (v : Matched s t Q R g g') :
    Matched s t P R (f ≫ g) (f' ≫ g') := by
  obtain ⟨m,a,b⟩ := P
  obtain ⟨n,c,d⟩ := Q
  obtain ⟨l,e,h⟩ := R
  obtain ⟨en,u⟩ := u
  change n = m at en
  subst n
  obtain ⟨el,v⟩ := v
  change l = m at el
  subst l
  refine ⟨rfl,?_⟩
  simp only [eqToHom_refl,comp_id] at u v ⊢
  simpa only [assoc,Iso.inv_hom_id_assoc] using (Both.joint s t _).comp u v

theorem next (u : Matched s t P Q f f') :
    Matched s t P.next Q.next (f ▷ X) (f' ▷ X') := by
  obtain ⟨m,a,b⟩ := P
  obtain ⟨n,c,d⟩ := Q
  obtain ⟨en,u⟩ := u
  change n = m at en
  subst n
  refine ⟨rfl,?_⟩
  simpa only [eqToHom_refl,comp_id,Place.next,whiskerRightIso_hom,whiskerRightIso_inv,
    comp_whiskerRight] using u.up

end Matched

namespace Place

def change (P : Place X X' A A') (u : A ≅ B) (v : A' ≅ B') : Place X X' B B' :=
  ⟨P.length,P.left ≪≫ u,P.right ≪≫ v⟩

variable (P : Place X X' A A') (u : A ≅ B) (v : A' ≅ B')

theorem forward : Matched s t P (P.change u v) u.hom v.hom := by
  refine ⟨rfl,?_⟩
  simp only [change,eqToHom_refl,comp_id,Iso.trans_inv,Iso.hom_inv_id_assoc,Iso.hom_inv_id]
  exact (Both.joint s t _).id

theorem backward : Matched s t (P.change u v) P u.inv v.inv := by
  refine ⟨rfl,?_⟩
  simp only [change,eqToHom_refl,comp_id,Iso.trans_hom,assoc,Iso.hom_inv_id_assoc,Iso.hom_inv_id]
  exact (Both.joint s t _).id

def transfer (a : s.Spans) (b : t.Spans) :
    (A ⟶ A) ≃ₗ[ℂ] (A' ⟶ A') :=
  (Linear.homCongr ℂ P.left.symm P.left.symm).trans
    ((Both.equiv a b P.length).trans (Linear.homCongr ℂ P.right P.right))

theorem graph (a : s.Spans) (b : t.Spans) {f g} :
    P.transfer a b f = g ↔ Matched s t P P f g := by
  rw [Matched.self_iff,Both.graph a b]
  change (P.right.inv ≫ Both.equiv a b P.length ((P.left.hom ≫ f) ≫ P.left.inv)) ≫ P.right.hom = g ↔ _
  rw [assoc P.left.hom,← Iso.eq_comp_inv,Iso.inv_comp_eq]

theorem transfer_id (a : s.Spans) (b : t.Spans) : P.transfer a b (𝟙 _) = 𝟙 _ :=
  (P.graph a b).mpr Matched.same

theorem transfer_comp (a : s.Spans) (b : t.Spans) (f g : A ⟶ A) :
    P.transfer a b (f ≫ g) = P.transfer a b f ≫ P.transfer a b g :=
  (P.graph a b).mpr (((P.graph a b).mp (rfl : P.transfer a b f = _)).comp
    ((P.graph a b).mp (rfl : P.transfer a b g = _)))

theorem last_of (P : Place X X' Z Z') {a : X ⊗ X ⟶ X ⊗ X} {a' : X' ⊗ X' ⟶ X' ⊗ X'}
    (h : ∀ n, Both s t (n+2) (last (tower X n) a) (last (tower X' n) a')) :
    Matched s t P.next.next P.next.next (last Z a) (last Z' a') := by
  apply Matched.self_iff.mpr
  simp only [next,whiskerRightIso_hom,whiskerRightIso_inv,
    reassoc_of% (last_natural P.left.hom a),reassoc_of% (last_natural P.right.hom a'),
    ← comp_whiskerRight,Iso.hom_inv_id,id_whiskerRight,comp_id]
  exact h _

end Place
end CatLib.BraidTower

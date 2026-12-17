/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 15:53:32 +08:00
-/
module

public import CatLib.FusionCategory.Connection.Mates
public import Mathlib.CategoryTheory.Idempotents.FunctorCategories

/-! # Splitting a vertically compatible idempotent

An idempotent on the fibre at a vertex lifts uniquely when evaluation
is full and faithful there. Its image is an actual endofunctor with a
crossing, and the projection and inclusion commute with the crossings.
-/

@[expose] public section
noncomputable section
namespace CatLib.Connection

open CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {C : Type*} [Category* C] {G X Y Z B : C ⥤ C}
    {χ : G ⋙ X ≅ X ⋙ G} {ψ : G ⋙ Y ≅ Y ⋙ G} {ζ : G ⋙ Z ≅ Z ⋙ G}
    {β : G ⋙ B ≅ B ⋙ G} {R W : C}

/-- Injectivity of evaluation on compatible endomorphisms. -/
def Detects (R : C) (χ : G ⋙ X ≅ X ⋙ G) : Prop :=
  ∀ u v : X ⟶ X, Factors.Compatible u χ χ → Factors.Compatible v χ χ →
    u.app R = v.app R → u = v

theorem Detects.faithful (h : Detects R χ) : FaithfulAt R χ := by
  intro u hu eq
  exact h u (𝟙 X) hu (by intro M; simp) eq

/-- A retract in the category of translations commuting with `G`. -/
structure Piece (χ : G ⋙ X ≅ X ⋙ G) (ψ : G ⋙ Y ≅ Y ⋙ G) where
  inc : Y ⟶ X
  proj : X ⟶ Y
  retract : inc ≫ proj = 𝟙 _
  inclusion : Factors.Compatible inc ψ χ
  projection : Factors.Compatible proj χ ψ

namespace Piece

variable (a : Piece χ ψ)

@[reassoc] theorem split (M : C) : a.inc.app M ≫ a.proj.app M = 𝟙 _ :=
  congr_app a.retract M

def append (a : Piece χ ψ) (β : G ⋙ B ≅ B ⋙ G) :
    Piece (joinIso χ β) (joinIso ψ β) where
  inc := Functor.whiskerRight a.inc B
  proj := Functor.whiskerRight a.proj B
  retract := by ext; simp only [NatTrans.comp_app,Functor.whiskerRight_app,
      ← B.map_comp,split,B.map_id,NatTrans.id_app,Functor.comp_obj]
  inclusion := a.inclusion.right β
  projection := a.projection.right β

include a in
theorem target (h : FullAt R ζ χ) : FullAt R ζ ψ := by
  intro f
  obtain ⟨u,hu,eu⟩ := h (f ≫ a.inc.app R)
  exact ⟨u ≫ a.proj,hu.comp a.projection,by
    rw [NatTrans.comp_app,eu,Category.assoc,split,Category.comp_id]⟩

include a in
theorem source (h : FullAt R χ ζ) : FullAt R ψ ζ := by
  intro f
  obtain ⟨v,hv,ev⟩ := h (a.proj.app R ≫ f)
  exact ⟨a.inc ≫ v,a.inclusion.comp hv,by rw [NatTrans.comp_app,ev,split_assoc]⟩

include a in
theorem detects (h : Detects R χ) : Detects R ψ := by
  intro u v hu hv eq
  have f := h (a.proj ≫ u ≫ a.inc) (a.proj ≫ v ≫ a.inc)
    (a.projection.comp (hu.comp a.inclusion)) (a.projection.comp (hv.comp a.inclusion))
    (by simp only [NatTrans.comp_app,eq])
  have k := congrArg (fun p => a.inc ≫ p ≫ a.proj) f
  simp only [Category.assoc,a.retract,Category.comp_id] at k
  simpa only [← Category.assoc,a.retract,Category.id_comp] using k

include a in
theorem lifting (full : FullAt R χ χ) (faith : Detects R χ) : SplitsAt R χ ψ :=
  .of_full (a.source full) (a.target full) (a.detects faith).faithful

section
theorem app_split {i : Y ⟶ X} {p : X ⟶ Y} (ip : i ≫ p = 𝟙 _) (M : C) :
    i.app M ≫ p.app M = 𝟙 _ := congr_app ip M

/-- Descend the crossing to the image of a commuting idempotent. -/
def crossing (χ : G ⋙ X ≅ X ⋙ G) (i : Y ⟶ X) (p : X ⟶ Y) (ip : i ≫ p = 𝟙 _)
    (comm : Factors.Compatible (p ≫ i) χ χ) : G ⋙ Y ≅ Y ⋙ G where
  hom := Functor.whiskerLeft G i ≫ χ.hom ≫ Functor.whiskerRight p G
  inv := Functor.whiskerRight i G ≫ χ.inv ≫ Functor.whiskerLeft G p
  hom_inv_id := by
    ext M
    have e := comm M
    rw [NatTrans.comp_app,NatTrans.comp_app] at e
    simp only [NatTrans.comp_app,Functor.whiskerLeft_app,Functor.whiskerRight_app,
      Category.assoc]
    rw [← Category.assoc (G.map _),← G.map_comp,
      ← Category.assoc (χ.hom.app _),← e,Category.assoc,Iso.hom_inv_id_app_assoc,
      Category.assoc,Piece.app_split ip,Category.comp_id,Piece.app_split ip]
    rfl
  inv_hom_id := by
    ext M
    have e := comm M
    rw [NatTrans.comp_app,NatTrans.comp_app] at e
    simp only [NatTrans.comp_app,Functor.whiskerLeft_app,Functor.whiskerRight_app,
      Category.assoc]
    rw [← Category.assoc (p.app _),← Category.assoc _ (χ.hom.app _),e,Category.assoc,
      Iso.inv_hom_id_app_assoc,← G.map_comp,← G.map_comp]
    simp only [Category.assoc,Piece.app_split ip,Category.comp_id,G.map_id,NatTrans.id_app]
    rfl

def descend (χ : G ⋙ X ≅ X ⋙ G) (i : Y ⟶ X) (p : X ⟶ Y) (ip : i ≫ p = 𝟙 _)
    (comm : Factors.Compatible (p ≫ i) χ χ) : Piece χ (crossing χ i p ip comm) where
  inc := i
  proj := p
  retract := ip
  inclusion M := by
    have e := comm M
    rw [NatTrans.comp_app,NatTrans.comp_app] at e
    simp only [crossing,NatTrans.comp_app,Functor.whiskerLeft_app,Functor.whiskerRight_app,
      Category.assoc,← G.map_comp]
    rw [← e,← Category.assoc,← Category.assoc,Piece.app_split ip]
    exact congrArg (· ≫ χ.hom.app M) (Category.id_comp _).symm
  projection M := by
    have e := comm M
    rw [NatTrans.comp_app,NatTrans.comp_app] at e
    simp only [crossing,NatTrans.comp_app,Functor.whiskerLeft_app,Functor.whiskerRight_app]
    rw [← Category.assoc,← Category.assoc,e,Category.assoc,← G.map_comp,
      Category.assoc,Piece.app_split ip,Category.comp_id]

end

theorem map (a : Piece χ ψ) {M N : C} (f : M ⟶ N) :
    Y.map f = a.inc.app M ≫ X.map f ≫ a.proj.app N := by
  rw [← Category.assoc,← a.inc.naturality,Category.assoc,split,Category.comp_id]

include a in
theorem additive [Preadditive C] [X.Additive] : Y.Additive where
  map_add := by
    intros
    simp only [a.map,X.map_add,Preadditive.add_comp,Preadditive.comp_add]

include a in
theorem linear (𝕜 : Type*) [Field 𝕜] [Preadditive C] [Linear 𝕜 C] [X.Linear 𝕜] :
    Y.Linear 𝕜 where
  map_smul := by
    intros
    simp only [a.map,X.map_smul,Linear.smul_comp,Linear.comp_smul]

end Piece

theorem image [IsIdempotentComplete C] (full : FullAt R χ χ) (faith : Detects R χ)
    (a : W ⟶ X.obj R) (b : X.obj R ⟶ W) (e : a ≫ b = 𝟙 _) :
    ∃ (Y : C ⥤ C) (ψ : G ⋙ Y ≅ Y ⋙ G), Nonempty (Piece χ ψ) ∧ Nonempty (Y.obj R ≅ W) := by
  obtain ⟨u,hu,q⟩ := full (b ≫ a)
  have idem : u ≫ u = u := by
    apply faith _ _ (hu.comp hu) hu
    rw [NatTrans.comp_app,q,Category.assoc,← Category.assoc a,e,Category.id_comp]
  obtain ⟨Y,i,p,ip,pi⟩ := IsIdempotentComplete.idempotents_split X u idem
  subst u
  refine ⟨Y,Piece.crossing χ i p ip hu,⟨Piece.descend χ i p ip hu⟩,?_⟩
  rw [NatTrans.comp_app] at q
  refine ⟨i.app R ≫ b,a ≫ p.app R,?_,?_⟩
  · rw [Category.assoc,← Category.assoc b,← q,Category.assoc,
      Piece.app_split ip,Category.comp_id,Piece.app_split ip]
  rw [Category.assoc,← Category.assoc (p.app _),q,Category.assoc,e,Category.comp_id,e]

end CatLib.Connection

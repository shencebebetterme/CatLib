/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 03:43:54 +08:00
-/
module

public import CatLib.CategoryTheory.Dagger.Polar.Iso

/-! # Polar decomposition of possibly unbounded natural transformations -/
@[expose] public section
noncomputable section
namespace CatLib.CStarCategory
open CategoryTheory Category
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C] [CStarCategory C]
variable {X Y Z W : C}

open CatLib.Unitary

theorem Positive.inv {e : X ≅ X} (P : Positive e.hom) : Positive e.inv := by
  have h := P.sandwich e.inv
  rwa [self_adjoint_inv P.adjoint,e.hom_inv_id,comp_id] at h

/-- Reutter 1.1. The horizontal arrows need not be invertible. -/
theorem root_square_natural {v : X ≅ Z} {w : Y ≅ W} (V : IsUnitaryIso v)
    (T : IsUnitaryIso w) (x : Z ⟶ W) (y : X ⟶ Y) (t : v.hom ≫ x = y ≫ w.hom) :
    root (positive_square (dagger y)) ≫ w.hom =
      w.hom ≫ root (positive_square (dagger x)) := by
  apply root_natural
  unfold IsUnitaryIso at V T
  have k := congrArg dagger t
  simp only [DaggerCategory.dagger_comp,V,T] at k
  have j : w.hom ≫ dagger x = dagger y ≫ v.hom := by
    apply (cancel_mono v.inv).mp
    rw [Category.assoc,k,← Category.assoc,w.hom_inv_id,id_comp,Category.assoc,v.hom_inv_id,comp_id]
  rw [DaggerCategory.dagger_dagger,DaggerCategory.dagger_dagger,
    Category.assoc,← t,← Category.assoc w.hom,j,Category.assoc]

variable {A : Type*} [Category* A] [DaggerCategory A] {F G : A ⥤ C}
    (H : PreservesDagger F) (K : PreservesDagger G)

def NatPositive (a : F ⟶ F) :=
  ∃ b : F ⟶ F, ∀ X, a.app X = b.app X ≫ dagger (b.app X)

def naturalRoot (a : F ⟶ F) (h : ∀ X, Positive (a.app X)) : F ⟶ F where
  app X := root (h X)
  naturality X Y f := (root_natural (h X) (h Y) (F.map f) (a.naturality f).symm).symm

omit [DaggerCategory A] in
theorem positive_iff (a : F ⟶ F) : NatPositive a ↔ ∀ X, Positive (a.app X) := by
  constructor
  · rintro ⟨b,t⟩ X
    exact ⟨b.app X,t X⟩
  · intro h
    exact ⟨naturalRoot a h,fun X => by
      dsimp [naturalRoot]
      rw [(root_positive (h X)).adjoint,root_square]⟩

omit [DaggerCategory A] in
theorem positive_root (a : F ⟶ F) (h : NatPositive a) :
    ∃! b : F ⟶ F, NatPositive b ∧ b ≫ b = a := by
  let p := (positive_iff a).mp h
  refine ⟨naturalRoot a p,⟨(positive_iff _).mpr (fun X => root_positive (p X)),?_⟩,?_⟩
  · ext X; exact root_square (p X)
  · rintro b ⟨q,hb⟩
    ext X
    apply ((positive_iff _).mp q X).unique (root_positive (p X))
    rw [root_square,← hb]
    rfl

include H K in
theorem square_adjoint (a : F ≅ G) {X Y : A} (f : X ⟶ Y) :
    dagger (F.map f) ≫ a.hom.app X = a.hom.app Y ≫ dagger (G.map f) := by
  rw [← H,← K,a.hom.naturality]

def naturalPhase (H : PreservesDagger F) (K : PreservesDagger G) (a : F ≅ G) : F ≅ G :=
  NatIso.ofComponents (fun X => phase (a.app X)) (fun f =>
    phase_natural (a.hom.naturality f) (square_adjoint H K a f))

def naturalModulus (H : PreservesDagger F) (K : PreservesDagger G) (a : F ≅ G) : F ≅ F :=
  NatIso.ofComponents (fun X => modulus (a.app X)) (fun f =>
    modulus_natural (a.hom.naturality f) (square_adjoint H K a f))

include H K in
theorem natural_polar (a : F ≅ G) :
    ∃ (u : F ≅ G) (p : G ≅ G), (∀ X, IsUnitaryIso (u.app X)) ∧ NatPositive p.hom ∧
      u ≪≫ p = a := by
  refine ⟨(naturalPhase K H a.symm).symm,(naturalModulus K H a.symm).symm,
    fun X => (phase_unitary (a.symm.app X)).symm,
    (positive_iff _).mpr (fun X => (modulus_positive (a.symm.app X)).inv),?_⟩
  have t : naturalModulus K H a.symm ≪≫ naturalPhase K H a.symm = a.symm := by
    apply Iso.ext
    ext X
    exact polar (a.symm.app X)
  exact congrArg Iso.symm t

end CatLib.CStarCategory

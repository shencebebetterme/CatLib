/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 17:39:49 +08:00
-/
module

public import CatLib.TensorCategory.RelativeModular.Projection

/-! # Characterization of the relative modular object by adjoints -/

@[expose] public section
noncomputable section
namespace CatLib.RelativeModular
open CategoryTheory MonoidalCategory Category Limits TensorFunctor
open Functor.Monoidal
set_option backward.isDefEq.respectTransparency false
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    {F : C ⥤ D} [F.Monoidal] {L I : D ⥤ C} (l : L ⊣ F) (a : F ⊣ I) {G : C ⥤ D} (b : I ⊣ G)

open Functor

/-- Definition 4.4. Here I denotes the first right adjoint. -/
def IsRelative (L I : D ⥤ C) (X : D) : Prop := Nonempty (tensorRight X ⋙ L ≅ I)

section
variable [RigidCategory D]

/-- Any object comparing the adjoints determines the second right adjoint. -/
def further {X : D} (e : tensorRight X ⋙ L ≅ I) : I ⊣ F ⋙ tensorRight (Xᘁ) :=
  ((tensorRightAdjunction X (Xᘁ)).comp l).ofNatIsoLeft e

def atUnit (V : D) : (F ⋙ tensorRight V).obj (𝟙_ C) ≅ V :=
  whiskerRightIso (εIso F).symm V ≪≫ λ_ V

include l b in
theorem recover {X : D} (h : IsRelative L I X) : Nonempty (Xᘁ ≅ G.obj (𝟙_ C)) := by
  obtain ⟨e⟩ := h
  exact ⟨(atUnit (F := F) (Xᘁ)).symm ≪≫ ((further l e).rightAdjointUniq b).app _⟩

include l in
theorem unique {X Y : D} (h : IsRelative L I X) (h' : IsRelative L I Y) : Nonempty (X ≅ Y) := by
  obtain ⟨e⟩ := h'
  obtain ⟨u⟩ := recover l (further l e) h
  let i : (Xᘁ : D) ≅ (Yᘁ : D) := u ≪≫ atUnit (F := F) _
  exact ⟨leftDualIso (HasRightDual.exact (X := X)) (exactPairingCongrRight (X := Y) i)⟩

variable [RigidCategory C]

/-- The comparison on the right of (4.4). -/
def comparison : tensorRight (ᘁ(G.obj (𝟙_ C))) ⋙ L ≅ I :=
  ((tensorRightAdjunction _ (G.obj (𝟙_ C))).comp l).leftAdjointUniq
    (b.ofNatIsoRight (rightTensor a b).symm)

/-- The comparison on the other side uses the other dual of G(1). -/
def comparisonLeft : tensorLeft ((G.obj (𝟙_ C))ᘁ) ⋙ L ≅ I :=
  ((tensorLeftAdjunction (G.obj (𝟙_ C)) _).comp l).leftAdjointUniq
    (b.ofNatIsoRight (leftTensor a b).symm)

include l a b in
theorem criterion (X : D) :
    IsRelative L I X ↔ Nonempty (X ≅ ᘁ(G.obj (𝟙_ C))) := by
  constructor
  · exact fun h => unique l h ⟨comparison l a b⟩
  · rintro ⟨e⟩
    exact ⟨isoWhiskerRight ((tensoringRight D).mapIso e) L ≪≫ comparison l a b⟩

include l a in
/-- Equivalence of (2) and (3) of Lemma 4.3. -/
theorem exists_iff : (∃ X, IsRelative L I X) ↔ I.IsLeftAdjoint := by
  constructor
  · rintro ⟨X,⟨e⟩⟩
    exact (further l e).isLeftAdjoint
  · intro h
    exact ⟨_,⟨comparison l a (Adjunction.ofIsLeftAdjoint I)⟩⟩

omit [RigidCategory C] in
include l in
theorem frobenius_iff {X : D} (h : IsRelative L I X) :
    Nonempty (L ≅ I) ↔ Nonempty (X ≅ 𝟙_ D) := by
  let u := isoWhiskerRight (rightUnitorNatIso D) L ≪≫ L.leftUnitor
  constructor
  · rintro ⟨e⟩
    exact unique l h ⟨u ≪≫ e⟩
  · rintro ⟨e⟩
    obtain ⟨i⟩ := h
    exact ⟨u.symm ≪≫ isoWhiskerRight ((tensoringRight D).mapIso e.symm) L ≪≫ i⟩
end

end CatLib.RelativeModular

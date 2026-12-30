/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 02:17:57 +08:00
-/
module

public import CatLib.FusionCategory.Witt.CentralEquivalence
public import CatLib.FusionCategory.Center.CanonicalAlgebra
public import CatLib.CategoryTheory.Monoidal.Isomorphic

/-! # Uniqueness of braided lifts of dominant tensor functors -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory Functor.LaxMonoidal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {B C : Type*} [Category* B] [Category* C] [MonoidalCategory B] [MonoidalCategory C]
  [BraidedCategory B] (F G : B ⥤ Center C) [F.Braided] [G.Braided]
local notation "U" => Center.forget C
local notation "P" => F ⋙ Center.forget C
local notation "Q" => G ⋙ Center.forget C

theorem underlying_comm_image (i : (P) ≅ (Q)) [i.hom.IsMonoidal] (X Y : B) :
    i.hom.app X ▷ (F.obj Y).1 ≫ ((G.obj X).2.β (F.obj Y).1).hom =
      ((F.obj X).2.β (F.obj Y).1).hom ≫ (F.obj Y).1 ◁ i.hom.app X := by
  have h : (i.hom.app X ⊗ₘ i.hom.app Y) ≫ ((G.obj X).2.β (G.obj Y).1).hom =
      ((F.obj X).2.β (F.obj Y).1).hom ≫ (i.hom.app Y ⊗ₘ i.hom.app X) := by
    apply (cancel_mono (μ (Q) Y X)).mp
    rw [Category.assoc, ← centralFunctor_braiding, ← Category.assoc,
      ← NatTrans.IsMonoidal.tensor, Category.assoc, ← i.hom.naturality,
      ← Category.assoc, centralFunctor_braiding, Category.assoc,
      NatTrans.IsMonoidal.tensor, Category.assoc]
  apply (cancel_mono (i.hom.app Y ▷ (G.obj X).1)).mp
  erw [Category.assoc,← HalfBraiding.naturality,Category.assoc,← tensorHom_def']
  erw [← Category.assoc,← MonoidalCategory.tensorHom_def]
  exact h

theorem underlying_comm_of_epi (i : (P) ≅ (Q)) [i.hom.IsMonoidal]
    (dom : ∀ W : C, ∃ (Y : B) (p : (F.obj Y).1 ⟶ W), ∀ Z : C, Epi (Z ◁ p)) (X : B) (W : C) :
    i.hom.app X ▷ W ≫ ((G.obj X).2.β W).hom =
      ((F.obj X).2.β W).hom ≫ W ◁ i.hom.app X := by
  obtain ⟨Y,p,hp⟩ := dom W
  let : Epi ((F.obj X).1 ◁ p) := hp _
  apply (cancel_epi ((F.obj X).1 ◁ p)).mp
  erw [whisker_exchange_assoc, HalfBraiding.naturality, ← Category.assoc,
    underlying_comm_image F G i, Category.assoc, HalfBraiding.naturality_assoc,
    whisker_exchange]

theorem monoidallyIsomorphic_of_forget_epi
    (dom : ∀ W : C, ∃ (Y : B) (p : (F.obj Y).1 ⟶ W), ∀ Z : C, Epi (Z ◁ p))
    (h : MonoidallyIsomorphic (P) (Q)) : MonoidallyIsomorphic F G := by
  obtain ⟨i,m⟩ := h
  let e : F ≅ G := NatIso.ofComponents
    (fun X => Center.isoMk ⟨i.hom.app X,underlying_comm_of_epi F G i dom X⟩)
    (fun f => Center.ext _ _ (i.hom.naturality f))
  have eq : Functor.whiskerRight e.hom (U) = i.hom := by ext; rfl
  let : (Functor.whiskerRight e.hom (U)).IsMonoidal := eq.symm ▸ m
  exact ⟨e,isMonoidal_of_whiskerRight (U) e.hom⟩

omit [MonoidalCategory B] [BraidedCategory B] [F.Braided] in
private theorem tensor_epi_of_split
    (dom : ∀ W : C, ∃ (Y : B) (p : (F.obj Y).1 ⟶ W), IsSplitEpi p) :
    ∀ W : C, ∃ (Y : B) (p : (F.obj Y).1 ⟶ W), ∀ Z : C, Epi (Z ◁ p) := by
  intro W
  obtain ⟨Y,p,hp⟩ := dom W
  exact ⟨Y,p, fun Z => inferInstanceAs (Epi ((tensorLeft Z).map p))⟩

theorem underlying_comm (i : (P) ≅ (Q)) [i.hom.IsMonoidal]
    (dom : ∀ W : C, ∃ (Y : B) (p : (F.obj Y).1 ⟶ W), IsSplitEpi p) (X : B) (W : C) :
    i.hom.app X ▷ W ≫ ((G.obj X).2.β W).hom =
      ((F.obj X).2.β W).hom ≫ W ◁ i.hom.app X :=
  underlying_comm_of_epi F G i (tensor_epi_of_split F dom) X W

theorem monoidallyIsomorphic_of_forget
    (dom : ∀ W : C, ∃ (Y : B) (p : (F.obj Y).1 ⟶ W), IsSplitEpi p)
    (h : MonoidallyIsomorphic (P) (Q)) : MonoidallyIsomorphic F G :=
  monoidallyIsomorphic_of_forget_epi F G (tensor_epi_of_split F dom) h

section
variable (k : Type*) [Field k] [IsAlgClosed k] {D : Type*} [Category* D] [FusionCategory k D]

omit [MonoidalCategory B] [BraidedCategory B] in
include k in
theorem center_dominant (H : B ⥤ Center D) [H.EssSurj] (W : D) :
    ∃ (Y : B) (p : (H.obj Y).1 ⟶ W), IsSplitEpi p := by
  let e := (Center.forget D).mapIso (H.objObjPreimageIso ((FusionCategory.centralInduction k D).obj W))
  exact ⟨_,e.hom ≫ (FusionCategory.centralInductionAdjunction k D).counit.app W,inferInstance⟩

end
end CatLib.FusionCenter

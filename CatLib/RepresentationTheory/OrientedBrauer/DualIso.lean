/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:39:13 +08:00
-/
module

public import CatLib.RepresentationTheory.OrientedBrauer.Comparison
import CatLib.CategoryTheory.Monoidal.Duality.MonoidalFamily

/-! # Transporting the choice of a dual strand -/

@[expose] public section
noncomputable section
namespace CatLib.OrientedBrauer
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- An isomorphism of the positive strands extends to an isomorphism
of dual pairs. -/
theorem dualIso {D : Type*} [Category* D] [MonoidalCategory D]
    {X X' Y Y' : D} [p : ExactPairing X Y] [q : ExactPairing X' Y'] (i : X ≅ X') :
    ∃ j : Y ≅ Y', η_ X Y ≫ (i.hom ⊗ₘ j.hom) = η_ X' Y' ∧
      (j.hom ⊗ₘ i.hom) ≫ ε_ X' Y' = ε_ X Y :=
  ⟨ExactPairing.rightMateIso i, ExactPairing.coevaluation_comp_rightMateIso i,
    ExactPairing.rightMateIso_comp_evaluation i⟩

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  {F G : C ⥤ D} [F.Monoidal] [G.Monoidal] (e : Comparison F G) (x y : C) [ExactPairing x y]

theorem Comparison.cup (h :
    (ε F ≫ F.map (η_ x y) ≫ δ F x y) ≫ ((e.iso x).hom ⊗ₘ (e.iso y).hom) =
      ε G ≫ G.map (η_ x y) ≫ δ G x y) :
    e.Natural (η_ x y) := by
  unfold Natural
  have eq : (e.iso (x ⊗ y)).hom =
      δ F x y ≫ ((e.iso x).hom ⊗ₘ (e.iso y).hom) ≫ μ G x y := by
    rw [← e.tensor,Functor.Monoidal.δ_μ_assoc]
  apply (cancel_epi (ε F)).mp
  rw [eq, ← Category.assoc (ε F) (e.iso _).hom, e.unit]
  simpa only [Category.assoc,Functor.Monoidal.δ_μ,Category.comp_id] using
    congrArg (fun f => f ≫ μ G x y) h

theorem Comparison.cap (h :
    ((e.iso y).hom ⊗ₘ (e.iso x).hom) ≫ μ G y x ≫ G.map (ε_ x y) ≫ η G =
      μ F y x ≫ F.map (ε_ x y) ≫ η F) :
    e.Natural (ε_ x y) := by
  unfold Natural
  have eq : (e.iso (𝟙_ C)).hom ≫ η G = η F := by
    apply (cancel_epi (ε F)).mp
    rw [← Category.assoc,e.unit,Functor.Monoidal.ε_η,Functor.Monoidal.ε_η]
  apply (cancel_epi (μ F y x)).mp
  apply (cancel_mono (η G)).mp
  rw [← Category.assoc (μ F _ _) (e.iso _).hom,e.tensor]
  simpa only [Category.assoc,eq] using h.symm

end CatLib.OrientedBrauer

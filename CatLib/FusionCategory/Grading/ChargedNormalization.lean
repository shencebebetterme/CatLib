/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:12:37 +08:00
-/
module

public import CatLib.FusionCategory.Grading.ChargedDiagram
public import CatLib.FusionCategory.Morita.BrauerPicardInterpolation
public import CatLib.AlgebraicTopology.CategoricalGroup.Transport

@[expose] public section

/-!
# Normalizing a Picard diagram at the neutral component

Every bimodule diagram admits a representative whose identity is the
regular bimodule on the nose. For a Picard diagram its positive pairings
then recover a charge on this representative.
-/

noncomputable section

namespace CatLib
open CategoryTheory MonoidalCategory CategoricalGroup
open BrauerPicard
open scoped CategoryTheory.Prod Classical

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 4096
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type (u+1)} [Category.{u} C] [FusionCategory k C]
open PicardMultiplication BrauerPicard.RegularDiagram
open CategoricalGroup.Pentagon
variable {G : Type u} [Group G]

local notation "ℬ" => BrauerPicard.pentagon k C
local notation "𝒥" => SingleObj Gᵐᵒᵖ
local notation "⋆" => SingleObj.star Gᵐᵒᵖ

namespace BrauerPicard

/-- Only the label of the unit needs changing. The reassociation pulls
back along the chosen balanced squares. -/
theorem exists_regular_comparison (y : (ℬ).Diagram 𝒥) :
    ∃ d : RegularDiagram k G C, ∃ z : Comparison d.val.toDiagramFrame y, z.pull = d.val := by
  have aux (g : G) : ∃ M : BrauerPicard k C, (g = 1 → M = regular k C) ∧
      Nonempty (Change M (y.obj (edge g))) := by
    by_cases h : g = 1
    · subst g
      exact ⟨regular k C, fun _ => rfl, ⟨(ofEquivalence_surjective
        (M := regular k C) (N := y.obj (edge 1)) (y.identityIso ⋆).inv).choose⟩⟩
    · exact ⟨_,fun e => (h e).elim,⟨BimoduleCategoryEquivalence.refl _ _ _⟩⟩
  choose M h J using aux
  let a (g : G) : Change (M g) (y.obj (edge g)) := Classical.choice (J g)
  let X : DiagramFrame (products k C) 𝒥 :=
    { obj f := M (degree f)
      comp {_ _ _} {f g l} p :=
        (Comparison.triangle (y.comp p) (a (degree f)) (a (degree g)) (a (degree l))).1 }
  let z : Comparison X y :=
    { J f := a (degree f)
      change {_ _ _} {f g l} p :=
        (Comparison.triangle (y.comp p) (a (degree f)) (a (degree g)) (a (degree l))).2 }
  exact ⟨⟨z.pull,h 1 rfl⟩,z,rfl⟩

end BrauerPicard
end CatLib



namespace CatLib.FusionGrading.ChargedExtension
open CategoryTheory MonoidalCategory CategoricalGroup
open PicardModule
open scoped CategoryTheory.Prod Classical
attribute [local instance] positiveMonoidal toBrauerPicardMonoidal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 4096
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type (u+1)} [Category.{u} C] [BraidedFusionCategory k C]
open PicardMultiplication BrauerPicard.RegularDiagram
open CategoricalGroup.Pentagon
variable {G : Type u} [Group G]
local notation "𝒟" => PicardModule.pentagon k C
local notation "ℬ" => BrauerPicard.pentagon k C
local notation "𝒥" => SingleObj Gᵐᵒᵖ
local notation "⋆" => SingleObj.star Gᵐᵒᵖ

theorem exists_presenting (x : (𝒟).Diagram 𝒥) : ∃ X : ChargedExtension k G C, X.Presents x := by
  obtain ⟨d,z,h⟩ := BrauerPicard.exists_regular_comparison (forgetDiagram x)
  obtain ⟨X,rfl⟩ := (FixedExtension.diagramEquiv k G C).surjective d
  let M (g : G) := x.obj (edge g)
  let U (g h : G) : Pairing (M g) (M h) (M (g*h)) := x.comp (edge_mul rfl)
  let J (g : G) := z.J (edge g)
  have t (g h : G) : (X.2.products.product g h).IsProductMap (U g h).val
      (J g) (J h) (J (g*h)) :=
    ⟨(z.change (edge_mul (rfl : g*h = _))).i, (z.change (edge_mul (rfl : g*h = _))).linear⟩
  let b := chargeOfProducts M (fun g h => (U g h).val) (fun g h => (U g h).property) J t
  have hb : b.Positive := fun g => through_action.{u,u+1} (J g)
  refine ⟨⟨X,b,hb⟩,z,h,fun g => ?_⟩
  exact (hb.lifts_iff g (D := M g) (J g)).mpr (fun _ _ => rfl)

end CatLib.FusionGrading.ChargedExtension

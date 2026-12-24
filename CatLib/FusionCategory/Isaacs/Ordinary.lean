/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 19:43:55 +08:00
-/
module

public import CatLib.FusionCategory.Isaacs.Group
public import CatLib.Models.FiniteGroupRepresentations.PseudoUnitary
public import CatLib.FusionCategory.Sphericalization.PerronConjugate
public import CatLib.TensorCategory.Unitary.PseudoUnitary

/-! # The ordinary spherical dimension on the representation category

The spherical structure with positive dimensions on complex
representations of a finite group gives the ordinary character
degrees, so (5.1) applies with no choice of pivotal data.
-/

@[expose] public section
noncomputable section
namespace CatLib.SphericalCharacter
open FiniteGroupRepresentations FiniteGroupCharacter CharacterProjector
open CategoryTheory MonoidalCategory FusionCenter GrothendieckRing
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 125000

variable {G : Type} [Group G] [Fintype G] [Fintype (SimpleClass (FDRep ℂ G))]
local notation "R" => FDRep ℂ G
local notation "I" => SimpleClass (FDRep ℂ G)
local notation "K" => GrothendieckRing (FDRep ℂ G)

variable (p : PivotalStructure (FDRep ℂ G)) (hs : p.IsSpherical)


theorem group_ordinary :
    ∃ p : PivotalStructure R, p.IsSpherical ∧ ∀ i : I, pivotalDimension ℂ p i.rep = degree i := by
  obtain ⟨q,h,pos⟩ := IntrinsicSphericalization.positive_spherical_of_pseudoUnitary
    (FiniteGroupRepresentations.pseudoUnitary G)
  refine ⟨q,h,fun i => ?_⟩
  rw [q.dimension_eq_fpDim_of_positive pos,fusionFPDim_eq_finrank,degree,FDRep.char_one,
    Complex.ofReal_natCast]

/-- Both the tuple count and strong integrality for ordinary characters. -/
theorem group_ordinary_formula :
    ∃ (p : PivotalStructure R) (hs : p.IsSpherical),
      (∀ i : I, pivotalDimension ℂ p i.rep = degree i) ∧ IsStronglyIsaacs p hs ∧
      ∀ {n : ℕ} (x y : G) (a : Fin n → G),
        joint p hs 0 (evaluation x) (evaluation y) (fun j => evaluation (a j)) / (Fintype.card G : ℂ) =
          (completions (Fin.cons x (Fin.cons y a)) 1).card := by
  obtain ⟨q,h,d⟩ := group_ordinary (G := G)
  refine ⟨q,h,d,group_strong q h,fun x y a => ?_⟩
  rw [← group_globalDim q h]
  exact group_joint_ordinary q h d _ _ _

end CatLib.SphericalCharacter

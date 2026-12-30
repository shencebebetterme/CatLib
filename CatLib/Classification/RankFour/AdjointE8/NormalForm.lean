/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:03:32 +08:00
-/
module

public import CatLib.Classification.RankFour.AdjointE8.Coordinates
public import CatLib.Classification.RankFour.AdjointE8.Centered
public import CatLib.Classification.RankFour.AdjointE8.Multiplicities
public import CatLib.Classification.RankFour.AdjointE8.Negative

/-! # A common trivalent presentation at each adjoint E₈ parameter -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.AdjointE8
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096

open FusionTable FusionCenter
local notation "L" => Model.adjointE8.table_laws
open Limits
open scoped goldenRatio
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid FusionCategory.center
set_option maxHeartbeats 2200000

/-- The chosen generators realize the four normal words. The coefficient
data are measured using the natural transformations of their regular action. -/
structure Frame (P : Realization ℂ L) (M : Coefficients) where
  A : P.C
  golden : A ≅ (P.labels 1).rep
  mixed : A ⊗ (P.labels 3).rep ≅ (P.labels 2).rep
  split : Splitting A (P.labels 3).rep
  recouples : split.diagram.Recouples M

variable (P : Realization ℂ L)

/-- Existence of a normalized trivalent basis for every realization,
without a specified pivotal structure or a chosen central lift. -/
theorem normal_form :
    ∃ M : Coefficients, Nonempty (Frame P M) ∧ M.Reduced (parameter P).trivalent ∧
      M.z = (parameter P).crossing := by
  let := Fintype.ofEquiv _ P.labels
  obtain ⟨j,⟨w⟩,⟨u⟩⟩ := central_fibonacci P.table_eq
  have dim : fusionFPDim ℂ j.rep = φ := by
    rw [← fpDim_center_underlying,fusionFPDim_iso ℂ w,golden_iff P.table_eq]
  let F := Fibonacci.Split.ofIso u
  obtain ⟨D⟩ := F.data dim
  obtain ⟨z,q,f,c⟩ := D.scaled.eigenvalues dim
  have phase : z^2 = (parameter P).scalar := by
    refine monodromy_unique P.table_eq
      (trivalent_monodromy P.table_eq j w D.scale ?_) (parameter_monodromy P)
    change D.scale.tr ≫ (β_ j.rep j.rep).hom ≫ (β_ j.rep j.rep).hom = _
    rw [← Category.assoc,f,Linear.smul_comp,f,smul_smul,sq]
  let Y := (P.labels 3).rep
  let m : j.rep.1 ⊗ Y ≅ (P.labels 2).rep :=
    (w ⊗ᵢ Iso.refl Y) ≪≫ (mixed_product P.table_eq).some
  let : Simple j.rep.1 := Simple.of_iso w
  let : Simple (j.rep.1 ⊗ Y) := Simple.of_iso m
  let s := (square_label P.table_eq m).some
  let S := Splitting.ofCenter D.scale s
  have ranks := cube_ranks P.table_eq w m
  obtain ⟨M,H,h₁,h₂⟩ := S.recouples ranks (Splitting.central D.scale s f c)
    (Splitting.golden_center F s D)
  obtain ⟨p,hs,_⟩ := spherical (C := P.C) ⟨P.identification⟩
  have g : D.a^2 + D.a = 1 := D.solve.2.2.2.1
  have E : M.Dimensions (parameter P).trivalent := by
    constructor
    · rw [h₁]; exact g
    · rw [h₁,h₂]; exact q
    · rw [h₁]; exact trivalent_product P g q phase
    · rw [trivalent_character P p hs]
      exact S.square_loop (trivalent_pairing P.table_eq).some H.triple p
  obtain ⟨T,N,G,hN,n⟩ := S.normalize ranks H E
  exact ⟨N,⟨⟨j.rep.1,w,m,T,G⟩⟩,hN,n.trans (h₂.trans
    ((parameter P).crossing_eq (D.scaled.primitive q) phase).symm)⟩

/-- In the same parameter fiber all the local recouplings can be made
literally equal, including both three-dimensional blocks. -/
theorem common_frame (Q : Realization ℂ L) (h : parameter P = parameter Q) :
    ∃ M : Coefficients, Nonempty (Frame P M) ∧ Nonempty (Frame Q M) := by
  obtain ⟨M,⟨X⟩,hM,z⟩ := normal_form P
  obtain ⟨N,Y,hN,w⟩ := normal_form Q
  rw [h] at hM z
  let : Simple X.A := Simple.of_iso X.golden
  let : Simple (X.A ⊗ (P.labels 3).rep) := Simple.of_iso X.mixed
  obtain ⟨S,H⟩ := X.split.match_coefficients X.recouples hM hN (z.trans w.symm)
  exact ⟨N,⟨⟨X.A,X.golden,X.mixed,S,H⟩⟩,Y⟩

end CatLib.RankFour.AdjointE8

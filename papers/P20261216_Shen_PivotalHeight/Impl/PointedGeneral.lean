/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 18:40:16 +08:00
-/
module

public import papers.P20261216_Shen_PivotalHeight.Impl.PointedBounds
public import papers.P20261216_Shen_PivotalHeight.Impl.PointedPair
public import CatLib.FusionCategory.ModularHeight.CyclicFour

/-! # Bounds from the local equivalence alone

The right labels, unit, positive twists, distinguished involution and its
monodromy character come from the equivalence with the negative metric
group of order four. The same equivalence glues the left factor and
matches the actual branches, including the two overlapping odd rows.
-/

@[expose] public section
noncomputable section
namespace CatLib.PivotalHeight
open CategoryTheory MonoidalCategory Limits ModularHeight Witt.Product FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
set_option maxRecDepth 3600
set_option synthInstance.maxSize 4096

theorem four_distinct (i j : Fin 4) (ne : i ≠ j)
    (ev : i = 0 ∨ i = 2 ∨ j = 0 ∨ j = 2) : (fourTwist i)⁻¹ ≠ (fourTwist j)⁻¹ := by
  have q₁ := twist_not_one
  have q₂ := twist_not_neg
  have q₃ : (1 : ℂ) ≠ -1 := by norm_num
  fin_cases i <;> fin_cases j <;> simp [fourTwist] at ne ev ⊢ <;> grind

variable {M : Witt.Model ℂ} {R : M.C} [MonObj R] {e : Fin 4 ≃ SimpleClass (LocalModules R)}

/-- Conclusion of Proposition 10.5 for a specified diagonal algebra. -/
def Blocks.PointedResult (B : Blocks e) : Prop :=
  B.boundary.rank = 24 * Module.finrank ℂ (R ⟶ R) ∧ B.Lifts (branch e 2) ∧
  (∀ n : ℕ, B.boundary.height = n → 24 * 2 ^ n ≤ B.boundary.rank) ∧
  (B.boundary.height = ⊤ → 48 ≤ B.boundary.rank) ∧
  ((∀ g : (Skeleton M.C)ˣ, g = 1) → Module.finrank ℂ (R ⟶ R) = 2 →
    B.boundary.height = ⊤ ∧ B.boundary.rank = 48)

namespace LinZhengRows
variable (L : LinZhengRows) (R : M.C) [MonObj R] (hR : IsConnectedEtaleAlgebraObject ℂ R)
    {s : RibbonStructure M.C}

/-- The algebra in the product of the two fixed factors with M for a
given choice of the braid-reversing equivalence. -/
abbrev glued (D : LocalDualEquivalence L.T.H.X L.T.hH R hR) (s : RibbonStructure M.C)
    (u : Fin 4 ≃ SimpleClass (LocalModules R)) : Blocks u :=
  Blocks.ofGluing (L.X.tensorProduct M) L.triv L.T.H.X L.T.hH R hR u D L.r s

/-- Every identification with the reverse of the local category of H
works, including either choice of the image of a cyclic generator. -/
theorem of_duality (D : LocalDualEquivalence L.T.H.X L.T.hH R hR) (hs : PositiveRibbon s) :
    ∃ u : Fin 4 ≃ SimpleClass (LocalModules R),
      (∀ i, s.θ.hom.app (branch u i) = (fourTwist i)⁻¹ • 𝟙 (branch u i)) ∧
      (L.glued R hR D s u).PointedResult := by
  let := LocalModules.braidedFusion ℂ R hR
  let := (LocalModules.braidedFusion ℂ R hR).rigid
  obtain ⟨E⟩ := L.T.right_equivalence R hR D
  have pt := four_pointed E
  obtain ⟨u,w,hu,hw,ord,character,theta⟩ :=
    four_negative_labels E (LocalModules.positiveRibbon R hR hs)
  have twist (i : Fin 4) :
      s.θ.hom.app (branch u i) = (fourTwist i)⁻¹ • 𝟙 (branch u i) := by
    have a := congrArg (LocalModules.forget R).map (theta i)
    rw [Functor.map_smul] at a
    exact a
  have rows (i : Fin 4) :
      Nonempty ((dualPartner L.T.H.X L.T.hH R hR u D i).obj.A ≅ L.W i) := by
    obtain ⟨j,h,b⟩ := L.T.partner_transfer R hR D u i hs pt (theta i)
    rw [equal_row L.odd i j h] at b
    exact b
  refine ⟨u,twist,proposition_10_5 (L.glued R hR D s u) hR hs ?_ ?_
    (fun i => (fourTwist i)⁻¹) twist four_distinct hu pt w hw ord ?_⟩
  · intro i
    exact (Linear.homCongr ℂ (rows i).some (rows i).some).finrank_eq.trans (L.weight i)
  · exact (rows 1).some ≪≫ eqToIso L.odd ≪≫ (rows 3).some.symm
  · intro i
    rw [character, ← inv_pow, inv_neg, inv_one]
    have t := Blocks.ofGluing_twist (L.X.tensorProduct M) L.triv L.T.H.X L.T.hH
      R hR u D L.r s i (twist_iso (rows i).some (L.twist i)) (twist i)
    rw [four_twist_sign] at t
    exact t

/-- A third factor with the specified metric presentation admits a matching
with the two fixed factors. -/
theorem of_presentation (hs : PositiveRibbon s) :
    letI := LocalModules.braidedFusion ℂ R hR
    LinearBraidedEquivalence ℂ (LocalModules R) (CyclicMetric.Ambient 1) →
    ∃ (D : LocalDualEquivalence L.T.H.X L.T.hH R hR)
      (u : Fin 4 ≃ SimpleClass (LocalModules R)),
      (∀ i, s.θ.hom.app (branch u i) = (fourTwist i)⁻¹ • 𝟙 (branch u i)) ∧
      (L.glued R hR D s u).PointedResult := by
  let := LocalModules.braidedFusion ℂ R hR
  intro E
  obtain ⟨F⟩ := L.T.equivalent
  let := LocalModules.braidedFusion ℂ L.T.H.X L.T.hH
  let := reverseBraiding (LocalModules L.T.H.X)
  let D : LocalDualEquivalence L.T.H.X L.T.hH R hR := (E.trans F.symm).reverse
  exact ⟨D,L.of_duality R hR D hs⟩

end LinZhengRows

end CatLib.PivotalHeight

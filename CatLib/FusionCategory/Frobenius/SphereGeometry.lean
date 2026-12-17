/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 09:52:30 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.HighRigidity
public import CatLib.FusionCategory.Frobenius.SphereBlock
public import CatLib.Modular.MugerNondegeneracy

/-! # Rigidity on the colored twist quotient

The ordered groups, the colored groups, the map between them and the
coefficient action are explicit. This criterion uses clutching maps,
boundary detection, semisimplicity and compatible periods in a small
braided model.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Sphere
open CategoryTheory MonoidalCategory Limits ArtinBraid DeligneTensorProduct ColoredBraid
open DualBlock FullFiber BraidPadding FusionCenter groupCohomology
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts fusionProductCategory reverseProductBraiding
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

variable (M : Type 1) [Category.{0} M] [BraidedFusionCategory ℂ M] [Fintype (SimpleClass M)]
    (r : RibbonStructure M) {n : ℕ} (w : Fin n → SimpleClass M)
local notation "Q" => color ℂ (ofFusion ℂ M M)
local notation "F" => SimpleClass.rep (C := M)
local notation "N" => ribbonTwistLevel r

open Boundary

/-- The geometric inputs for one modular category. The threshold on all
multiplicities is uniform in the word and in the cohomology class. -/
def Geometry : Prop :=
  ∃ (C : Type) (_ : SmallCategory C) (_ : FusionCategory ℂ C) (_ : BraidedCategory C)
    (e : FusionProduct ℂ M M ≌ C) (_ : e.functor.Linear ℂ)
    (_ : e.functor.Braided) (_ : e.inverse.Braided)
    (p : PivotalStructure C) (D : Clutching (Ordered N)) (l : ℕ),
  ∀ (n : ℕ) (w : Fin n → SimpleClass M), 5 ≤ n → (∀ i, l ≤ content w i) →
    Detects D (orderedMap N w) (coefficients M r w) ∧
    Dilation.HasPeriods (modelColors Q e (Fintype.equivFin (SimpleClass M)).symm) p
      (pulledTwist e.inverse (reverseProductTwist ℂ M r))
      (content w ∘ (Fintype.equivFin (SimpleClass M)).symm)
      D (orderedMap N w) (coefficients M r w)

theorem high_vanishing (modular : r.IsModular ℂ) (h : Geometry M r) : HighVanishing M r := by
  obtain ⟨C,cat,fus,br,e,hl,hb,hi,p,D,l,data⟩ := h
  let σ := (Fintype.equivFin (SimpleClass M)).symm
  obtain ⟨k,hk⟩ := diagonal_rigidity M r (r.isMugerNondegenerate_of_isModular ℂ modular) e σ p
  refine ⟨max 5 (max l k),?_⟩
  intro n w hw
  have hu : content w (fusionUnitClass ℂ) ≤ n :=
    (Fintype.card_subtype_le _).trans (le_of_eq (Fintype.card_fin n))
  have hn : 5 ≤ n := (le_max_left _ _).trans ((hw _).trans hu)
  obtain ⟨hd,hp⟩ := data n w hn (fun i =>
    (le_max_of_le_right (le_max_left _ _)).trans (hw i))
  exact hk (content w ∘ σ)
    (fun i => (le_max_of_le_right (le_max_right _ _)).trans (hw (σ i)))
    D (orderedMap N w) (by omega) (perm N (stabilizer w))
    (ordered_range N w).ge (coefficients M r w) hd hp

/-- A class locally trivial at the disk twists is globally trivial
after the high-content comparison. -/
theorem parabolic_of_vanishing (h : Subsingleton (H1 (coefficients M r w)))
    (b : cocycles₁ (TwistQuotient.inflate (coefficients M r w)))
    (boundary : ∀ g : stabilizer w, DiskTwist g.val →
      ∃ x : coefficients M r w, b g = (coefficients M r w).ρ (projection N _ g) x - x) :
    H1π _ b = 0 :=
  TwistQuotient.vanishing (twists (stabilizer w)) (exponent N _) (coefficients M r w)
    h b boundary

end CatLib.Frobenius.Sphere

/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:21:35 +08:00
-/
module

public import CatLib.FusionCategory.Braid.Tower.Compression
public import CatLib.FusionCategory.Braid.Tower.ChannelAdjoint
public import CatLib.FusionCategory.Unitarity.Forms.TwoChannels

/-! # Positive transfer across a two-step diamond

The annular compression of a quadratic crossing measures how much of
a path can remain on its original line. A strict bound on that scalar
forces the product of the other two edge coefficients to be positive.
-/

@[expose] public section
noncomputable section
namespace CatLib.BraidTower
open CategoryTheory Category Limits MonoidalCategory ArtinBraid FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1150000

variable {C : Type*} [Category.{0} C] [FusionCategory ℂ C] [BraidedCategory C]
  {D : ContravariantTensor C} {i j k z x : SimpleClass C}
  {pi : D.Form i.rep} {pj : D.Form j.rep} {pk : D.Form k.rep}
  {pz : D.Form z.rep} {px : D.Form x.rep} {c d : ℂˣ}

/-- Transfer from the normalized path through j to the path through k. -/
theorem positive_path (r : RibbonStructure C) (u s : ℂ) (ne : j ≠ k)
    (v : D.Channel pj (D.tensor pz px) 1) (w : D.Channel pi (D.tensor pj px) 1)
    (m : D.Channel pk (D.tensor pz px) c) (n : D.Channel pi (D.tensor pk px) d)
    (rank : Module.finrank ℂ (i.rep ⟶ (z.rep ⊗ x.rep) ⊗ x.rep) = 2)
    (unitary : D.adj (D.tensor px px) (D.tensor px px) (β_ x.rep x.rep).hom =
      (β_ x.rep x.rep).inv)
    (quadratic : (β_ x.rep x.rep).hom ≫ (β_ x.rep x.rep).hom =
      u • 𝟙 _ + s • (β_ x.rep x.rep).hom)
    (bound : ∀ a : ℂ, (twistScalar ℂ r z * twistScalar ℂ r i - (twistScalar ℂ r j)^2 * u) * a =
      twistScalar ℂ r z * twistScalar ℂ r i * s → ‖a‖ < 1) :
    ∃ t : ℝ, 0 < t ∧ (d : ℂ) * (c : ℂ) = t := by
  let V := v.whisker px
  let g : D.Channel pi (D.tensor (D.tensor pz px) px) 1 := {
    toRetract := w.toRetract.trans V.toRetract
    adj_i := by
      rw [Retract.trans_i,Retract.trans_r,D.adj_comp pi (D.tensor pj px),
        V.isometry_i,w.isometry_i,Units.val_one,one_smul]
    adj_r := by
      rw [Retract.trans_i,Retract.trans_r,D.adj_comp _ (D.tensor pj px),
        V.isometry_r,w.isometry_r,Units.val_one,inv_one,one_smul] }
  have ortho {a b : SimpleClass C} (h : a ≠ b) (f : a.rep ⟶ b.rep) : f = 0 := by
    by_contra nf
    have := isIso_of_hom_simple nf
    exact h (SimpleClass.eq_of_iso (asIso f))
  rw [← Units.val_mul]
  apply g.positive_of_unitary (n.compose (m.whisker px)) _ _ rank
    (lastCrossing x.rep z.rep) (lastCrossing_unitary pz unitary)
  · intro a entry
    exact bound a (lastCrossing_compression r v.toRetract w.toRetract u s a quadratic entry)
  · change (w.i ≫ v.i ▷ x.rep) ≫ m.r ▷ x.rep ≫ n.r = 0
    rw [assoc,← assoc (v.i ▷ x.rep),← comp_whiskerRight,ortho ne (v.i ≫ m.r)]
    simp
  · change (n.i ≫ m.i ▷ x.rep) ≫ v.r ▷ x.rep ≫ w.r = 0
    rw [assoc,← assoc (m.i ▷ x.rep),← comp_whiskerRight,ortho ne.symm (m.i ≫ v.r)]
    simp

end CatLib.BraidTower

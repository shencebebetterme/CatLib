/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 08:02:03 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PullRibbon
public import CatLib.FusionCategory.Frobenius.GradedDuality
public import CatLib.TensorCategory.Ribbon.Vafa.Torsion

/-! # Vafa's theorem gives integral twists on the graded word model -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.BraidCoordinates
open CategoryTheory MonoidalCategory MonoidalOpposite FusionCenter FusionMultiplicity FusionMultiplicity.Rules
open FusionTree FusionTree.Exterior
open scoped NNReal Classical
attribute [local instance] RigidForm.fusion RigidForm.rigid line_simple FusionCategory.reverseTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {I M : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    {N : Rules I M} (P : N.RigidForm ℂ) [BraidedCategory P.Space] {cup cap : I → ℂˣ}
    {d : FusionTree I × FusionTree I → ℕ} {l : Lattice ℂ P.line d}
    {p : PivotalStructure P.Space} {δ : ℂ} {w : AbsoluteValue ℂ ℝ≥0}
    (h : WordLattice p δ (BraidCoordinates.moves P cup cap) w l)


include h

theorem crossings : SumFrame.Crossings P.line l w where
  hom x y := h.fixed (.crossing false x y)
  inv x y := h.fixed (.crossing true y x)

theorem twist_leaf (r : RibbonStructure P.Space) (u : I) :
    l.sizes w (leaf u) (leaf u) (r.θ.hom.app (P.line u)) ≤ 1 := by
  let := SimpleClass.fintype ℂ P.Space
  let i := SimpleClass.of (P.line u)
  let f := SimpleClass.repOfIso (P.line u)
  have he : r.θ.hom.app (P.line u) = twistScalar ℂ r i • 𝟙 (P.line u) := by
    apply (cancel_epi f.hom).mp
    rw [Linear.comp_smul,Category.comp_id]
    refine (r.θ.hom.naturality f.hom).trans ?_
    change r.θ.hom.app i.rep ≫ f.hom = _
    erw [← twistScalar_smul_id ℂ r i,Linear.smul_comp,Category.id_comp]
  have hz : w (twistScalar ℂ r i) ≤ 1 := by
    obtain ⟨n,hn,eq⟩ := isOfFinOrder_iff_pow_eq_one.mp
      (twistScalar_isOfFinOrder ℂ r i (Vafa.simpleTwist_isOfFinOrder ℂ r i))
    apply (pow_le_pow_iff_left₀ (by simp) (by simp) hn.ne').mp
    rw [← map_pow,eq,map_one,one_pow]
  rw [he,Lattice.sizes,basisSize.smul]
  exact mul_le_one' hz (h.id (leaf u))

theorem twist (r : RibbonStructure P.Space) {X : P.Space} (x : SumFrame P.line X) :
    SumFrame.norm x x l w (r.θ.hom.app X) ≤ 1 :=
  SumFrame.twist_sum x h (crossings P h) r (twist_leaf P h r)

end CatLib.Frobenius.BraidCoordinates

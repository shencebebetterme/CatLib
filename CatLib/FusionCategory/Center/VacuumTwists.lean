/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 11:48:36 +08:00
-/
module

public import CatLib.FusionCategory.Center.BranchGramVacuum
public import CatLib.FusionCategory.ModularHeight.Criterion

/-! # Recovering twists from induction and vacuum multiplicities -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter PivotalDescent
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable {D : Type 1} [Category.{0} D] [FusionCategory ℂ D]

/-- Pivotal descent identifies the twists on the image of the central functor. -/
theorem PivotalDescent.Induces.twist_on_simple {C : Type*} [Category* C]
    [BraidedFusionCategory ℂ C] {F : C ⥤ Center D} [F.Braided] [F.Additive] [F.Linear ℂ]
    {r : RibbonStructure C} {p : PivotalStructure D} (h : Induces F r.toBraidingTwist p)
    (hp : p.IsSpherical) (i : SimpleClass C) :
    (ribbonCenterOfSpherical ℂ p hp).θ.hom.app (F.obj i.rep) =
      twistScalar ℂ r i • 𝟙 _ := by
  have e : (ribbonCenterOfSpherical ℂ p hp).θ.hom.app (F.obj i.rep) =
      F.map (r.θ.hom.app i.rep) := by
    apply Center.ext
    let : IsIso (centerDrinfeld (F.obj i.rep)) := by
      rw [← centerDrinfeldIso_underlying]
      exact (Center.forget D).map_isIso (drinfeldIso (F.obj i.rep)).hom
    apply (cancel_mono (centerDrinfeld (F.obj i.rep))).mp
    exact (centerBraidingTwist_induced p _).trans (h i.rep).symm
  erw [e, ← twistScalar_smul_id ℂ r i, F.map_smul, F.map_id]
  rfl

namespace Witt.Product

/-- For each simple of the second factor one nonzero vacuum entry suffices
to determine its twist from the first factor. -/
theorem twist_of_vacuum {X Y : Model ℂ} (w : Product X Y (center ℂ D))
    (p : PivotalStructure D) (hp : p.IsSpherical)
    {r : RibbonStructure X.C} {s : RibbonStructure Y.C}
    (hr : ∀ i : SimpleClass X.C, (ribbonCenterOfSpherical ℂ p hp).θ.hom.app (w.F.obj i.rep) =
      twistScalar ℂ r i • 𝟙 _)
    (j : SimpleClass Y.C) (i : SimpleClass X.C) (nz : w.vacuumMatrix i j ≠ 0)
    (eq : twistScalar ℂ r i * twistScalar ℂ s j = 1) :
    (ribbonCenterOfSpherical ℂ p hp).θ.hom.app (w.G.obj j.rep) =
      twistScalar ℂ s j • 𝟙 _ := by
  let := FusionCategory.center ℂ D
  let := BraidedFusionCategory.ofExisting ℂ (Center D)
  let := SimpleClass.fintype ℂ D
  let := SimpleClass.fintype ℂ (Center D)
  let t := ribbonCenterOfSpherical ℂ p hp
  let := w.addG
  let := w.linG
  let := w.brG
  let := FusionImage.simple ℂ w.G w.gg j.rep
  let b := twistScalar ℂ t (SimpleClass.of (w.G.obj j.rep))
  have hb : t.θ.hom.app (w.G.obj j.rep) = b • 𝟙 _ :=
    (Vafa.twist_of_simple ℂ t _).symm
  have f := Restriction.twist_fixed p t (centerBraidingTwist_induced p) (w.simplePairs.1 (i,j))
  have a : twistScalar ℂ t (w.simplePairs.1 (i,j)) = 1 :=
    mul_right_cancel₀ nz (f.trans (one_mul _).symm)
  have e : b = twistScalar ℂ s j := mul_left_cancel₀ (Vafa.twistUnit ℂ r i).ne_zero
    ((w.twist_at_pair i j _ (w.simplePairs.2 i j) (hr i) hb).symm.trans (a.trans eq.symm))
  rw [← e]
  exact hb

end Witt.Product
end CatLib

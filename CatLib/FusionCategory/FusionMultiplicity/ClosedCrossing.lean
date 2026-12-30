/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 19:25:45 +08:00
-/
module

public import CatLib.FusionCategory.FusionMultiplicity.MonomialSimplicity
public import CatLib.FusionCategory.FusionMultiplicity.LineDuality
public import CatLib.Modular.PositiveTwist

/-! # Closing a half-braiding on the simple summands of its carrier -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionChannels
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace FusionCenter
variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- Slide a projection through the crossing using its right mate. -/
theorem closure_summand {X L Y : C} [HasRightDual X] (b : HalfBraiding X)
    (d : ExactPairing L Y) (p : X ⟶ L) (i : L ⟶ X) :
    η_ X (Xᘁ) ≫ (p ≫ i) ▷ (Xᘁ : C) ≫ (b.β _).hom ≫ ε_ X (Xᘁ) =
      d.coevaluation' ≫ i ▷ Y ≫ (b.β Y).hom ≫ Y ◁ p ≫ d.evaluation' := by
  let : HasRightDual L := {rightDual := Y,exact := d}
  rw [comp_whiskerRight,Category.assoc,← Category.assoc,← coevaluation_comp_rightAdjointMate p,
    Category.assoc,whisker_exchange_assoc,b.naturality_assoc,rightAdjointMate_comp_evaluation]
  rfl

end FusionCenter

namespace FusionMultiplicity.Rules.MonomialCrossing
variable {I k : Type} [Fintype I] [DecidableEq I] [Field k] {M : Type} [Fintype M] [DecidableEq M] {N : Rules I M}
    (P : MonomialCrossing N k)
local notation "L" => GradedVec.line k
local notation "X" => P.carrier

def inc (a : I) : L a ⟶ X := (homFromLine a _).symm (P.v a)

def proj (a : I) : X ⟶ L a :=
  hom fun b => if h : b = a then by
    subst b
    exact (P.coeff a).smulRight (lineOne a)
    else 0

omit [Fintype M] in
theorem inc_v (a : I) : component (P.inc a) a (lineOne a) = P.v a :=
  (homFromLine a _).apply_symm_apply _

omit [Fintype M] in
theorem proj_v {a : I} (ha : a ∈ P.support) :
    component (P.proj a) a (P.v a) = lineOne a := by
  simp [proj,P.coeff_v ha]

theorem resolution : ∑ a ∈ P.support.toFinset, P.proj a ≫ P.inc a = 𝟙 X := by
  apply hom_ext
  intro a
  apply LinearMap.ext
  intro x
  let ev : (X ⟶ X) →ₗ[k] Fiber X a := {
    toFun f := component f a x
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  change ev (∑ i ∈ P.support.toFinset, P.proj i ≫ P.inc i) = ev (𝟙 X)
  rw [map_sum]
  change (∑ i ∈ P.support.toFinset, component (P.proj i ≫ P.inc i) a x) = x
  by_cases ha : a ∈ P.support
  · rw [Finset.sum_eq_single a]
    · simp only [component_comp,proj,component_hom,dite_true,LinearMap.smulRight_apply,
        map_smul,P.inc_v,P.span]
    · intro i _ hi
      simp [proj,Ne.symm hi]
    · simp [ha]
  · simp [P.off ha x]

/-- The contribution of a supported degree fixed by crossing its dual. -/
theorem slice (a b : I) (s : k) (ha : a ∈ P.support) (fix : P.σ b a = a)
    (ad : N.allows b a N.unit N.unitSlot) :
    N.pairCup a b s ≫ N.tensorHom (P.inc a) (𝟙 (L b)) ≫ P.cross (L b) ≫
      N.tensorHom (𝟙 (L b)) (P.proj a) ≫ N.pairCap b a =
      (s * P.R a b N.unit) • 𝟙 (N.tensorUnit k) := by
  apply from_line_ext
  have eq : N.pure (L b) X b (P.σ b a) N.unit N.unitSlot (lineOne b) (P.v _) =
      N.pure (L b) X b a N.unit N.unitSlot (lineOne b) (P.v _) :=
    congrArg (fun t => N.pure (L b) X b t N.unit N.unitSlot (lineOne b) (P.v t)) fix
  change component _ N.unit N.unitGenerator = component _ N.unit N.unitGenerator
  simp only [component_comp,pairCup_generator,map_smul,tensorHom_pure,component_id,P.inc_v,
    P.cross_v _ _ _ _ ha,eq,P.proj_v ha,pairCap_generator _ _ _ ad,component_smul_apply,smul_smul]

end FusionMultiplicity.Rules.MonomialCrossing
end CatLib

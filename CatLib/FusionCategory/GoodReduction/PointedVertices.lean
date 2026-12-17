/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:15:54 +08:00
-/
module

public import CatLib.FusionCategory.GoodReduction.PointedSlots
public import CatLib.FusionCategory.FusionMultiplicity.PathCoordinates

/-! # Pointed vertices in the category of a recoupling system -/

@[expose] public section
noncomputable section
namespace CatLib.FusionMultiplicity.Rules.PointedSlots
open CategoryTheory MonoidalCategory CatLib.FusionChannels
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {I M G k : Type} [DecidableEq I] [DecidableEq M] [Fintype I] [Fintype M]
    [Group G] [Field k] {N : Rules I M} (s : PointedSlots N G) (A : N.Recoupling k)

abbrev simpleLine (a : G) : A.Space := GradedVec.line k (s.label a)

local notation "L" => s.simpleLine A

/-- The canonical vertex in the unique allowed channel. -/
def edge (a b : G) {d : G} (_ : a*b = d) : GradedVec.line k (s.label d) ⟶
    N.tensor (GradedVec.line k (s.label a)) (GradedVec.line k (s.label b)) :=
  (homFromLine (s.label d) _).symm (N.pure (GradedVec.line k (s.label a)) (GradedVec.line k (s.label b)) (s.label a) (s.label b) (s.label d)
    (s.slot a b) (lineOne _) (lineOne _))

abbrev vertex (a b : G) {d : G} (p : a*b = d) : L d ⟶ L a ⊗ L b := s.edge a b p

theorem vertex_generator (a b : G) {d : G} (p : a*b = d) :
    component (s.edge (k := k) a b p) (s.label d) (lineOne (s.label d)) =
      N.pure (GradedVec.line k (s.label a)) (GradedVec.line k (s.label b)) (s.label a) (s.label b) (s.label d)
        (s.slot a b) (lineOne _) (lineOne _) :=
  (homFromLine (s.label d) _).apply_symm_apply _

theorem vertex_ne_zero (a b : G) {d : G} (p : a*b = d) : s.vertex A a b p ≠ 0 := by
  intro h
  subst d
  have eq := s.vertex_generator (k := k) a b rfl
  change s.edge (k := k) a b rfl = 0 at h
  rw [h] at eq
  let f := N.desc (L a) (L b) (s.label (a*b)) fun i j _ =>
    (atDegree (lineCoord (k := k) (s.label a)) i).smulRight (atDegree (lineCoord (k := k) (s.label b)) j)
  have he := congrArg f eq
  change f 0 = _ at he
  simp [f, s.sole, atDegree] at he

theorem vertex_assoc (a b c : G) :
    s.vertex A (a*b) c rfl ≫ s.vertex A a b rfl ▷ L c ≫ (α_ (L a) (L b) (L c)).hom =
      s.coeff A a b c • (s.vertex A a (b*c) (mul_assoc a b c).symm ≫ L a ◁ s.vertex A b c rfl) := by
  change s.edge (k := k) (a*b) c rfl ≫ N.tensorHom (s.edge a b rfl) (𝟙 _) ≫ assocHom A _ _ _ =
    s.coeff A a b c • (s.edge a (b*c) (mul_assoc a b c).symm ≫
      N.tensorHom (𝟙 _) (s.edge b c rfl))
  apply (homFromLine (s.label (a*b*c)) _).injective
  rw [map_smul]
  have app {X : GradedVec k I} (f : GradedVec.line k (s.label (a*b*c)) ⟶ X) :
      homFromLine (s.label (a*b*c)) X f = component f (s.label (a*b*c)) (lineOne _) := rfl
  simp only [app, component_comp, vertex_generator, tensorHom_pure, component_id, assocHom_pure]
  rw [Finset.sum_eq_single (s.right a b c)]
  · rfl
  · intro q _ hq
    have hz : A.F (s.label a) (s.label b) (s.label c) (s.label (a*b*c)) (s.left a b c) q = 0 := by
      by_contra hn
      exact hq (s.right_unique a b c (A.supportF _ _ _ _ _ _ hn).2)
    unfold left at hz
    rw [hz,zero_smul]
  · simp

end CatLib.FusionMultiplicity.Rules.PointedSlots

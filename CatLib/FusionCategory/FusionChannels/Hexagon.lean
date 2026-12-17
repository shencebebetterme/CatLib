/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 20:42:09 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.HexagonInduction
public import CatLib.FusionCategory.FusionChannels.LineProduct

/-! # The hexagon on a single fusion channel

For a fixed last label `c`, the scalar hexagon is equivalent to the categorical
hexagon with the last object the homogeneous line `V_c`. Reading off the
coefficient of a fusion tree proves the converse direction. The set of labels
on which the scalar equation holds is consequently closed under fusion.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory
namespace CatLib.FusionChannels

variable {I k : Type} [Fintype I] [DecidableEq I] [Field k] (N : FusionChannels I)

/-- The right-associated fusion tree in `V_a ⊗ (V_b ⊗ V_c)` with intermediate label `j`. -/
def rightLineTree (a b c d j : I) :
    Fiber (N.tensor (GradedVec.line k a) (N.tensor (GradedVec.line k b) (GradedVec.line k c))) d :=
  N.pure _ _ a j d (lineOne a) (N.lineTensorGenerator b c j)

/-- Project to the `j`-summand of the right-associated fusion tree. -/
def rightLineProj (a b c d j : I) :
    N.tensor (GradedVec.line k a) (N.tensor (GradedVec.line k b) (GradedVec.line k c)) ⟶
      GradedVec.line k d :=
  N.tensorHom (𝟙 _) (N.lineProj b c j) ≫ N.lineProj a j d

/-- Projection to an allowed tree extracts its coefficient from any linear combination. -/
theorem rightLineProj_sum (a b c d j : I) (hj : N.allows b c j) (hd : N.allows a j d)
    (r : I → k) :
    component (N.rightLineProj (k := k) a b c d j) d (∑ t, r t • N.rightLineTree a b c d t) =
      r j • lineOne (k := k) d := by
  rw [map_sum, Finset.sum_eq_single j]
  · simp only [map_smul, rightLineProj, rightLineTree, component_comp, tensorHom_pure,
      component_id, N.lineProj_generator b c j hj]
    exact congrArg (r j • ·) (N.lineProj_generator a j d hd)
  · intro t _ ht
    have hz : component (N.lineProj b c j) t (N.lineTensorGenerator (k := k) b c t) = 0 :=
      @Subsingleton.elim _ (GradedVec.line_off k (Ne.symm ht)) _ _
    simp [rightLineProj, rightLineTree, hz]
  · simp

/-- Equality of two tree expansions forces equality of their coefficients on every
admissible intermediate channel. -/
theorem rightLineTree_coefficient (a b c d j : I) (hj : N.allows b c j) (hd : N.allows a j d)
    (r s : I → k)
    (h : ∑ t, r t • N.rightLineTree (k := k) a b c d t =
         ∑ t, s t • N.rightLineTree (k := k) a b c d t) :
    r j = s j := by
  have he := congrArg (component (N.rightLineProj a b c d j) d) h
  rw [N.rightLineProj_sum a b c d j hj hd, N.rightLineProj_sum a b c d j hj hd] at he
  have hh := congrFun he ⟨rfl⟩
  change r j * 1 = s j * 1 at hh
  simpa using hh

namespace Recoupling
variable {N} (A : N.Recoupling k)
    (symm : ∀ a b c, N.allows a b c = N.allows b a c) (R : I → I → I → k)

/-- Crossing a fixed graded object past a variable object, as a natural transformation. -/
def exchange (X : A.Space) : tensorLeft X ⟶ tensorRight X where
  app Y := N.crossingHom R X Y
  naturality _ _ f := N.crossing_naturality symm R (𝟙 X) f

/-- The forward scalar hexagon with the last tensor factor fixed at weight `c`. -/
def ChannelHexagon (c : I) : Prop :=
  ∀ a b d i j, ∑ l, A.F a b c d i l * R a l d * A.F b c a d l j =
    R a b i * A.F b a c d i j * R a c j

/-- The forward scalar hexagon at `c` is exactly the half-braiding equation
with the last tensor factor equal to the simple line `V_c`. -/
theorem channelHexagon_iff (c : I) :
    A.ChannelHexagon R c ↔ ∀ X : A.Space,
      RightHexagon (A.exchange symm R X) (show A.Space from GradedVec.line k c) := by
  let Z := GradedVec.line k c
  refine Iff.trans ?_ (forall_congr' fun X : A.Space ↦
    (RightHexagon.iff_associator (u := A.exchange symm R X)
      (Z := show A.Space from GradedVec.line k c)).symm)
  change A.ChannelHexagon R c ↔ ∀ X Y : GradedVec k I,
    assocHom A X Y Z ≫ N.crossingHom R X (N.tensor Y Z) ≫ assocHom A Y Z X =
      N.tensorHom (N.crossingHom R X Y) (𝟙 Z) ≫ assocHom A Y X Z ≫
        N.tensorHom (𝟙 Y) (N.crossingHom R X Z)
  constructor
  · intro h X Y
    apply N.leftTriple_hom_ext
    intro a b u d i x y z
    by_cases he : c = u
    · subst u
      simp only [component_comp, assocHom_pure, N.crossingHom_pure symm, map_sum, map_smul,
        tensorHom_pure, component_id, LinearMap.smul_apply, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_smul, ← mul_assoc, h a b d i]
    · have hz : z = 0 := @Subsingleton.elim _ (GradedVec.line_off k he) _ _
      simp [hz]
  · intro h a b d i j
    by_cases hj : N.allows c a j ∧ N.allows b j d
    · let X := GradedVec.line k a
      let Y := GradedVec.line k b
      have he := congrArg (fun f ↦ component f d
        (N.pure (N.tensor X Y) Z i c d (N.pure X Y a b i (lineOne a) (lineOne b)) (lineOne c)))
        (h X Y)
      simp only [component_comp, assocHom_pure, N.crossingHom_pure symm, map_sum, map_smul,
        tensorHom_pure, component_id, LinearMap.smul_apply, Finset.smul_sum, smul_smul] at he
      rw [Finset.sum_comm] at he
      simp_rw [← Finset.sum_smul, ← mul_assoc] at he
      exact N.rightLineTree_coefficient b c a d j hj.1 hj.2
        (fun t ↦ ∑ l, A.F a b c d i l * R a l d * A.F b c a d l t)
        (fun t ↦ R a b i * A.F b a c d i t * R a c t) he
    · have hl (l : I) : A.F b c a d l j = 0 := by
        by_contra hn
        have hs := A.supported b c a d l j hn
        simp only [Bool.and_eq_true] at hs
        exact hj ⟨hs.1.2, hs.2⟩
      have hr : A.F b a c d i j = 0 := by
        by_contra hn
        have hs := A.supported b a c d i j hn
        simp only [Bool.and_eq_true] at hs
        exact hj ⟨(symm c a j).trans hs.1.2, hs.2⟩
      simp [hl, hr]

include symm in
/-- If `V_c` occurs in `V_a ⊗ V_b`, the hexagons at `a,b` imply the hexagon at `c`. -/
theorem channelHexagon_of_fusion {a b c : I} (hc : N.allows a b c)
    (ha : A.ChannelHexagon R a) (hb : A.ChannelHexagon R b) : A.ChannelHexagon R c := by
  apply (A.channelHexagon_iff symm R c).mpr
  intro X
  have h := ((A.channelHexagon_iff symm R a).mp ha X).tensor
    ((A.channelHexagon_iff symm R b).mp hb X)
  apply h.of_retract
  refine ⟨N.lineIncl a b c, N.lineProj a b c, ?_⟩
  exact (N.lineIncl_proj (k := k) a b c).trans (ite_eq_left hc)

end Recoupling
end CatLib.FusionChannels

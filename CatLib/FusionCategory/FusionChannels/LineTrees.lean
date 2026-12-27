/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:20:00 +08:00
-/
module

public import CatLib.FusionCategory.FusionChannels.Hexagon

/-! # Coefficients of maps between simple fusion trees -/

@[expose] public section
noncomputable section
namespace CatLib.FusionChannels
open CategoryTheory
variable {I k : Type} [Fintype I] [DecidableEq I] [Field k] (N : FusionChannels I)
local notation "L" => GradedVec.line k

def leftLineTree (a b c d i : I) : Fiber (N.tensor (N.tensor (L a) (L b)) (L c)) d :=
  N.pure _ _ i c d (N.lineTensorGenerator a b i) (lineOne c)

def leftLineProj (a b c d i : I) : N.tensor (N.tensor (L a) (L b)) (L c) ⟶ L d :=
  N.tensorHom (N.lineProj a b i) (𝟙 _) ≫ N.lineProj i c d

/-- A map from three homogeneous lines to a homogeneous line is
determined by its values on the left-associated trees. -/
theorem lineTriple_ext {a b c d : I}
    {f g : N.tensor (N.tensor (L a) (L b)) (L c) ⟶ L d}
    (h : ∀ i, component f d (N.leftLineTree a b c d i) =
      component g d (N.leftLineTree a b c d i)) : f = g := by
  apply N.leftTriple_hom_ext
  intro u v w t i x y z
  by_cases td : d = t
  swap
  · exact @Subsingleton.elim _ (GradedVec.line_off k td) _ _
  subst t
  by_cases au : a = u
  swap
  · have hx : x = 0 := @Subsingleton.elim _ (GradedVec.line_off k au) _ _
    simp [hx]
  subst u
  by_cases bv : b = v
  swap
  · have hy : y = 0 := @Subsingleton.elim _ (GradedVec.line_off k bv) _ _
    simp [hy]
  subst v
  by_cases cw : c = w
  swap
  · have hz : z = 0 := @Subsingleton.elim _ (GradedVec.line_off k cw) _ _
    simp [hz]
  subst w
  have hx : x = x ⟨rfl⟩ • lineOne (k:=k) a := by funext r; exact (mul_one _).symm
  have hy : y = y ⟨rfl⟩ • lineOne (k:=k) b := by funext r; exact (mul_one _).symm
  have hz : z = z ⟨rfl⟩ • lineOne (k:=k) c := by funext r; exact (mul_one _).symm
  rw [hx,hy,hz]
  simp only [map_smul,LinearMap.smul_apply]
  rw [show component f d (N.pure _ _ i c d (N.pure (L a) (L b) a b i
    (lineOne a) (lineOne b)) (lineOne c)) = _ from h i]
  rfl

theorem leftLineProj_apply (a b c d i j : I) (hj : N.allows a b j) (hd : N.allows j c d) :
    component (N.leftLineProj (k:=k) a b c d j) d (N.leftLineTree a b c d i) =
      if i=j then lineOne (k:=k) d else 0 := by
  rw [leftLineProj,leftLineTree,component_comp,tensorHom_pure,component_id]
  by_cases h : i=j
  · subst j
    rw [ite_eq_left rfl,N.lineProj_generator _ _ _ hj]
    exact N.lineProj_generator i c d hd
  · simp [h,N.lineProj_generator_off a b (Ne.symm h)]

theorem rightLineProj_assoc (A : N.Recoupling k) (a b c d i j : I)
    (hj : N.allows b c j) (hd : N.allows a j d) :
    component (N.rightLineProj a b c d j) d
      (component (assocHom A _ _ _) d (N.leftLineTree a b c d i)) =
      A.F a b c d i j • lineOne d := by
  rw [leftLineTree,lineTensorGenerator,assocHom_pure]
  exact N.rightLineProj_sum a b c d j hj hd _

theorem leftUnitorHom_line (a : I) :
    N.leftUnitorHom (L a) = N.lineProj N.unit a a := by
  apply N.lineTensor_hom_ext
  intro d hd
  rw [N.unit_left,decide_eq_true_eq] at hd
  subst d
  rw [N.lineProj_generator _ _ _ (by simp [N.unit_left]),lineTensorGenerator,N.leftUnitorHom_pure]
  exact one_smul _ _

theorem rightUnitorHom_line (a : I) :
    N.rightUnitorHom (L a) = N.lineProj a N.unit a := by
  apply N.lineTensor_hom_ext
  intro d hd
  rw [N.unit_right,decide_eq_true_eq] at hd
  subst d
  rw [N.lineProj_generator _ _ _ (by simp [N.unit_right]),lineTensorGenerator,N.rightUnitorHom_pure]
  exact one_smul _ _

theorem crossing_lineProj (symm : ∀ a b c, N.allows a b c = N.allows b a c)
    (R : I → I → I → k) (a b c : I) :
    N.crossingHom R (L a) (L b) ≫ N.lineProj b a c = R a b c • N.lineProj a b c := by
  apply N.lineTensor_hom_ext
  intro d hd
  by_cases e : c=d
  · subst d
    have h : N.allows b a c := by rwa [symm]
    rw [component_comp,component_smul_apply,N.lineProj_generator a b c hd,lineTensorGenerator,
      N.crossingHom_pure symm,map_smul]
    exact congrArg (R a b c • ·) (N.lineProj_generator b a c h)
  · exact @Subsingleton.elim _ (GradedVec.line_off k e) _ _

end CatLib.FusionChannels

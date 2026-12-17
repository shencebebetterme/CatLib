/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 22:52:39 +08:00
-/
module

public import CatLib.FusionCategory.Center.BraidedPairS
public import CatLib.FusionCategory.Center.PrimitiveIndicatorPeriod
public import CatLib.Modular.CongruenceGeneratorTest
public import CatLib.Modular.PrimitiveRowLifts

/-! # Reduction of the central congruence theorem to positive primitive inversion

Every first row over the residue ring admits positive coprime lifts. Primitive
indicator periodicity makes the associated functional independent of these
lifts. Translation adds a full turn. Inversion then suffices to recover
the action on a principal congruence subgroup.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory Matrix ModularGroup CongruenceProjection
open scoped Classical MatrixGroups
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory ℂ C] [Fintype (SimpleClass C)]
  [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]
  (p : PivotalStructure C) (hs : p.IsSpherical) (r : RibbonStructure (Center C))
  (ht : CenterTwistInducedBy p r.toBraidingTwist)
local notation "ρ" => centerModularRepresentation p hs r ht
local notation "ν" => centerIndicator p r ht
local notation "V" => EuclideanSpace ℂ (SimpleClass (Center C))

/-- Geometric reciprocity exchanges the two positive coprime indices and
reverses one winding. -/
def CenterPrimitiveInversion : Prop :=
  ∀ (Y : C) (a b : ℕ), IsCoprime ((a+1:ℕ):ℤ) ((b+1:ℕ):ℤ) → ∀ v : V,
    ν Y a ((b+1:ℕ):ℤ) (ρ S v) = ν Y b (-((a+1:ℕ):ℤ)) v

/-- Action of the integral translation on the linear indicator functional. -/
theorem centerIndicator_translation (Y : C) (m : ℕ) (l : ℤ) (v : V) :
    ν Y m l (ρ T v) = ν Y m (((m+1:ℕ):ℤ)+l) v := by
  apply Finset.sum_congr rfl
  intro i _
  have t := (exists_center_modular_representation p hs r ht).choose_spec.2 v i
  change (ρ T v) i = _ at t
  rw [t,generalizedIndicator_add_degree]
  ring

/-- Positive primitive inversion implies invariance of every degree-one
indicator under the principal subgroup at the categorical twist level. -/
theorem centerDegreeOneInvariance_of_primitiveInversion (inv : CenterPrimitiveInversion p hs r ht) :
    CenterDegreeOneInvariance p hs r ht := by
  let N := ribbonTwistLevel r
  let : NeZero N := ⟨(ribbonTwistLevel_pos r).ne'⟩
  let π := reduction N
  let period := (ribbonTwistLevel_dvd_iff r N).mp (dvd_refl N)
  choose a b cop col₁ col₂ using fun x : SL(2,ZMod N) => exists_positive_primitive_row x
  intro g hg i v
  let Y := i.rep
  let F (x : SL(2,ZMod N)) (w : V) := ν Y (a x) ((b x+1:ℕ):ℤ) w
  have value (x : SL(2,ZMod N)) (m : ℕ) (l : ℤ) (prim : IsCoprime ((m+1:ℕ):ℤ) l)
      (first : ((m+1:ℕ):ZMod N) = x 0 0) (second : (l : ZMod N) = x 0 1) (w : V) :
      F x w = ν Y m l w := by
    apply centerIndicator_primitive_modEq p hs r ht period Y _ _ _ _ (cop x) prim
    · exact (ZMod.natCast_eq_natCast_iff ..).mp ((col₁ x).trans first.symm)
    · apply (ZMod.intCast_eq_intCast_iff _ _ N).mp
      simpa only [Int.cast_natCast] using (col₂ x).trans second.symm
  let R : SL(2,ℤ) →* Equiv.Perm V := {
    toFun := fun h => (ρ h).toEquiv
    map_one' := by rw [map_one]; rfl
    map_mul' := fun h k => by rw [map_mul]; rfl }
  have s (x : SL(2,ZMod N)) (w : V) : F (x*π S) w = F x (R S w) := by
    have row : (x*π S) 0 0 = x 0 1 ∧ (x*π S) 0 1 = -x 0 0 := by
      simp [π,reduction_inversion,inversion,Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two]
    have neg : IsCoprime ((b x+1:ℕ):ℤ) (-((a x+1:ℕ):ℤ)) := (cop x).symm.neg_right
    refine (value _ (b x) _ neg ((col₂ x).trans row.1.symm) ?_ w).trans (inv Y _ _ (cop x) w).symm
    simpa only [Int.cast_neg,Int.cast_natCast] using (congrArg Neg.neg (col₁ x)).trans row.2.symm
  have t (x : SL(2,ZMod N)) (w : V) : F (x*π T) w = F x (R T w) := by
    have row : (x*π T) 0 0 = x 0 0 ∧ (x*π T) 0 1 = x 0 0 + x 0 1 := by
      simp [π,reduction_translation,upper,Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two]
    let A : ℤ := (a x+1:ℕ)
    let B : ℤ := (b x+1:ℕ)
    have prim : IsCoprime A (A+B) := by
      obtain ⟨s,t,h⟩ := cop x
      exact ⟨s-t,t,by change s*A+t*B=1 at h; linear_combination h⟩
    refine (value _ (a x) (A+B) prim ((col₁ x).trans row.1.symm) ?_ w).trans
      (centerIndicator_translation p hs r ht Y _ _ w).symm
    simpa only [A,B,Int.cast_add,Int.cast_natCast] using (congrArg₂ (·+·) (col₁ x) (col₂ x)).trans row.2.symm
  have action := modular_functionals_of_generators R F s t g 1 v
  change F (1*π g) v = F 1 (ρ g v) at action
  have id : π g = 1 := hg
  rw [id,one_mul] at action
  have base (w : V) := value 1 0 0 (by exact ⟨1,0,by norm_num⟩) (by simp) (by simp) w
  exact (base _).symm.trans (action.symm.trans (base _))

/-- Inversion on the primitive positive rows for the category and its center
suffices for the unrestricted principal-kernel inclusion. -/
theorem centerCongruenceKernel_of_primitiveInversion
    [IsFusionCategory ℂ (Center (Center C))] [Fintype (SimpleClass (Center (Center C)))]
    (r₂ : RibbonStructure (Center (Center C))) (ht₂ : CenterTwistInducedBy (centerPivotal p) r₂.toBraidingTwist)
    (single : CenterPrimitiveInversion p hs r ht)
    (double : CenterPrimitiveInversion (centerPivotal p) (centerPivotal_spherical hs) r₂ ht₂) :
    CenterCongruenceKernel p hs r ht :=
  centerCongruenceKernel_of_degreeOneInvariance p hs r ht r₂ ht₂
    (centerDegreeOneInvariance_of_primitiveInversion p hs r ht single)
    (centerDegreeOneInvariance_of_primitiveInversion _ _ _ _ double)

end CatLib.FusionCenter

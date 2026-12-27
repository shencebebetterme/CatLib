/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:53:41 +08:00
-/
module

public import CatLib.FusionCategory.Grading.PicardCrossedExtension
public import CatLib.FusionCategory.Grading.PicardCentralUnit
public import CatLib.FusionCategory.Grading.BalancedClassification
public import CatLib.FusionCategory.Grading.PicardTensorator
public import CatLib.GroupTheory.AssociatorNormalization

/-! # The fourth obstruction and braided crossed fusion realizations

Each scalar correction of the Picard sector associator gives an actual
faithfully graded fusion category with a tensor action and crossed braiding.
The realization functor identifies the pieces and their prescribed binary
products. The scalar pentagon equation is also necessary.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [Group G]
  {C : Type (u+1)} [Category.{u} C]

namespace TensorReassociation.GradedStructure
variable {H : Type (u+1)} [Category.{u} H] [Preadditive H] [Linear k H]
    {A : TensorReassociation H} {D : A.GradedStructure k G}

/-- An actual action and crossed braiding on the realizing fusion category. -/
def FusionRealization.HasCrossedStructure {s : G → G → G → kˣ} (R : D.FusionRealization s) :
    Prop :=
  ∃ (_ : CategoricalGroupAction G R.C) (_ : TensorGroupAction k G R.C),
    Nonempty (CrossedBraiding R.grading)

variable [Finite G] [FusionCategory k C] [Fintype (SimpleClass C)]
    {B : Type (u+1)} [Category.{u} B] [FusionCategory k B]

/-- Realize a corrected homogeneous multiplication in any equivalent graded model. -/
def ExtensionData.realizationIn (S : D.ExtensionData B) (j : D.Correction)
    {γ : FusionGrading k C G} (hf : γ.IsFaithful) (r : (S.system j).Realization γ) :
    D.FusionRealization j.val where
  C := C
  grading := γ
  faithful := hf
  F := r.functor
  additive := r.additive
  linear := r.linear
  ff := r.ff
  preserves := r.preserves
  exhaustive g Y y := by
    obtain ⟨X,d,⟨e⟩⟩ := r.exists_preimage ⟨g,Y,y⟩
    exact ⟨X,d,⟨γ.homogeneousInclusion.mapIso e⟩⟩
  μ := Functor.Monoidal.μIso r.functor
  natural := Functor.LaxMonoidal.μ_natural r.functor
  associativity := Functor.LaxMonoidal.associativity r.functor

end TensorReassociation.GradedStructure

variable [Finite G] [CharZero k]

namespace PicardMultiplication.CompatibleReassociation
variable [FusionCategory k C] {P : PicardMultiplication k G C}
    {a : P.Reassociation} (h : P.CompatibleReassociation a) (b : P.NeutralCharge)
include h b

/-- The realization may be chosen braided crossed for each individual
scalar solution, preserving the multiplication and the corrected associator. -/
theorem crossed_realizable_iff (s : G → G → G → kˣ) :
    (∃ R : (P.homogeneousGrading a).FusionRealization s, R.HasCrossedStructure) ↔
      ∀ Z, ((P.homogeneousGrading a).rescale s).PentagonAt Z := by
  refine ⟨fun ⟨R,_⟩ => R.pentagon,fun w => ?_⟩
  let j : (P.homogeneousGrading a).Correction := ⟨s,w⟩
  let S := ((P.presentation a).rescale j.val).extensionData (h.neutralTensor j)
  have m := (h.system j).grading.hasCrossedModel_of_central (h.system j).faithful
    (h.neutralCrossing j b).some.central
  obtain ⟨D,c,t,f,δ,q,v,d,r,⟨e⟩⟩ := m
  let R := S.realizationIn j.afterRescale d ((h.system j).restrict δ e.symm)
  have ex : ∃ R : (P.homogeneousGrading a).FusionRealization (j.afterRescale.val * j.val),
      R.HasCrossedStructure := ⟨R.ofRescale,⟨q,v,r⟩⟩
  rwa [show j.afterRescale.val * j.val = s from one_mul _] at ex

end PicardMultiplication.CompatibleReassociation

namespace BraidedAutEquivClass.LiftClasses
variable [BraidedFusionCategory k C] {L : Type (u+1)} [Group L]
    {ρ : L →* BraidedAutEquivClass k C} {nd : IsMugerNondegenerate C} {ι : G →* L}
    {x : LiftClasses ρ} {P : PicardMultiplication k G C}

/-- Vanishing of the lift's fourth obstruction is equivalent to existence
of a braided crossed realization of its homogeneous multiplication. -/
theorem HasSectors.sectorObstruction₄_eq_zero_iff_crossed (p : HasSectors nd ι x P)
    {a : P.Reassociation} (h : P.CompatibleReassociation a) :
    sectorObstruction₄ nd ι x = 0 ↔
      ∃ s, ∃ R : (P.homogeneousGrading a).FusionRealization s, R.HasCrossedStructure := by
  rw [p.sectorObstruction₄_eq_zero_iff h]
  exact exists_congr (fun s => (h.realizable_iff s).trans
    (h.crossed_realizable_iff p.neutralCharge.some s).symm)

open PicardMultiplication.CoherentReassociation

/-- Each cocycle twist of a coherent family admits an actual crossed
realization. The realization uses the specified cocycle as its associator
multiplier on the homogeneous generators. -/
theorem HasSectors.crossed_twist (p : HasSectors nd ι x P) (c : P.CoherentReassociation)
    {z : G → G → G → kˣ} (hz : IsAssociatorCocycle z) :
    ∃ R : (P.homogeneousGrading c.val).FusionRealization z, R.HasCrossedStructure := by
  apply (c.property.1.crossed_realizable_iff p.neutralCharge.some _).mpr
  apply (P.scale_pentagon_iff c.val z).mp
  rw [← c.twist_val hz]
  exact (c.twist hz).property.2

/-- On the prescribed sector products, translation by a third cohomology
class is a normalized cocycle twist followed by a balanced tensorator.
The twisted multiplication has a crossed fusion realization. -/
theorem HasSectors.crossed_vadd_iff (p : HasSectors nd ι x P)
    (v : sectorObstruction₄ nd ι x = 0) (c d : P.CoherentReassociation)
    (ξ : groupCohomology (trivialAssociatorCoefficients G kˣ) 3) :
    letI := p.coherentTorsor v
    ξ +ᵥ classOf c = classOf d ↔
      ∃ (z : G → G → G → kˣ) (hz : IsAssociatorCocycle z), IsNormalizedAssociator z ∧
        hz.cohomologyClass = ξ ∧
        (∃ R : (P.homogeneousGrading c.val).FusionRealization z, R.HasCrossedStructure) ∧
        ∃ J : P.BalancedTensorator, J.Intertwines (c.twist hz).val d.val := by
  let := p.coherentTorsor v
  let b := (p.coherent_iff.mpr v).some
  constructor
  · intro e
    obtain ⟨ω,hω,rfl⟩ := exists_associatorCocycle_of_class ξ
    obtain ⟨z,hz,n,q⟩ := hω.exists_normalized
    have a := (hω.cohomologyClass_eq_iff hz).mpr q
    rw [a] at e
    exact ⟨z,hz,n,a.symm,p.crossed_twist c hz,
      (classOf_eq_iff_balanced _ _).mp ((b.vadd_mk c hz).symm.trans e)⟩
  · rintro ⟨z,hz,_,rfl,_,w⟩
    exact (b.vadd_mk c hz).trans ((classOf_eq_iff_balanced _ _).mpr w)

end BraidedAutEquivClass.LiftClasses
end CatLib

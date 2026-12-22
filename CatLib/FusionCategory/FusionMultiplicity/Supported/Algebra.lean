/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 01:53:46 +08:00
-/
module

public import CatLib.FusionCategory.FusionMultiplicity.Supported.Multiplication
public import CatLib.FusionCategory.Frobenius.ConnectedQuotient
public import Mathlib.CategoryTheory.Monoidal.Bimod

/-! # Subgroup algebras and bimodules on sets of homogeneous lines -/

@[expose] public section
noncomputable section
namespace CatLib.FusionMultiplicity.Rules.Supported
open CategoryTheory MonoidalCategory Limits FusionChannels
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {I M k : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M] [Field k]
    {N : Rules I M} (D : N.Recoupling k)

structure SubgroupData (S : Set I) : Prop where
  unit : N.unit ∈ S
  closed : Closed N S S S
  trivial : TrivialOn D S S S
  inverse : ∀ a ∈ S, ∃ b ∈ S, N.allows a b N.unit N.unitSlot

variable {D} {S : Set I} (A : SubgroupData D S)

namespace SubgroupData

def algebra : Mon D.Space where
  X := obj k S
  mon :=
    { one := one N S
      mul := mul N S S S
      one_mul := unit_left A.unit S
      mul_one := unit_right A.unit S
      mul_assoc := assoc D S A.closed A.closed A.trivial }

def bimodule {T : Set I} (lt : Closed N S T T) (rt : Closed N T S T)
    (l : TrivialOn D S S T) (r : TrivialOn D T S S) (m : TrivialOn D S T S) :
    Bimod A.algebra A.algebra where
  X := obj k T
  actLeft := mul N S T T
  actRight := mul N T S T
  one_actLeft := unit_left A.unit T
  actRight_one := unit_right A.unit T
  left_assoc := assoc D T A.closed lt l
  middle_assoc := assoc D T lt rt m
  right_assoc := by
    apply (cancel_epi (α_ (show D.Space from obj k T) A.algebra.X A.algebra.X).hom).mp
    rw [Iso.hom_inv_id_assoc]
    exact (assoc D T rt A.closed r).symm

omit [DecidableEq I] in
theorem normalized {Y : GradedVec k I} (f : Y ⟶ obj k S) (nz : f ≠ 0) :
    ∃ a ∈ S, ∃ x : Fiber Y a, component f a x = v S a := by
  by_contra hn
  apply nz
  apply FusionChannels.hom_ext
  intro a
  apply LinearMap.ext
  intro x
  rw [component_zero_apply]
  by_cases ha : a ∈ S
  swap
  · exact off ha _
  by_contra h
  let c := coeff S a (component f a x)
  have hc : c ≠ 0 := by
    intro z
    exact h ((span S a _).symm.trans ((congrArg (· • v S a) z).trans (zero_smul ..)))
  apply hn
  refine ⟨a,ha,c⁻¹ • x,?_⟩
  rw [map_smul]
  exact (congrArg (c⁻¹ • ·) (span S a (component f a x)).symm).trans (inv_smul_smul₀ hc _)

include A in
theorem section_of_ideal {Y : GradedVec k I} (f : Y ⟶ obj k S) (nz : f ≠ 0)
    (u : N.tensor Y (obj k S) ⟶ Y)
    (comm : u ≫ f = N.tensorHom f (𝟙 (obj k S)) ≫ mul N S S S) :
    ∃ w : N.tensorUnit k ⟶ Y, w ≫ f = one N S := by
  obtain ⟨a,ha,x,hx⟩ := normalized f nz
  obtain ⟨b,hb,ab⟩ := A.inverse a ha
  let z := N.pure Y (obj k S) a b N.unit N.unitSlot x (v S b)
  let w := (homFromLine N.unit Y).symm (component u N.unit z)
  refine ⟨w,?_⟩
  apply from_line_ext
  change component (w ≫ f) N.unit N.unitGenerator = component (one N S) N.unit N.unitGenerator
  have h : component w N.unit N.unitGenerator = component u N.unit z :=
    (homFromLine _ _).apply_symm_apply _
  rw [component_comp,h,← component_comp,comm,component_comp,one_v]
  unfold z
  rw [Rules.tensorHom_pure,component_id,hx,mul_v S ha hb ab]

variable [IsAlgClosed k] [RigidCategory D.Space]

omit [IsAlgClosed k] in
theorem simple_regular : Simple (RightModules.regular A.algebra.X) := by
  let := FusionCategory.ofExisting k D.Space
  apply Frobenius.SimpleQuotient.regular_simple k A.algebra.X
  · have hv : v (k:=k) S N.unit ≠ 0 := by
      intro z
      have eq := coeff_v (k:=k) A.unit
      rw [z,map_zero] at eq
      exact zero_ne_one eq
    intro h
    apply hv
    have eq := congrArg (fun f : A.algebra.X ⟶ A.algebra.X => component f N.unit (v S N.unit)) h
    exact eq
  · rintro Y f _ hf ⟨u,hu⟩
    obtain ⟨w,hw⟩ := A.section_of_ideal f hf u hu
    let w' : 𝟙_ D.Space ⟶ Y := w
    have hw' : w' ≫ f = MonObj.one := hw
    have e : (w' ▷ A.algebra.X ≫ u) ≫ f = (λ_ A.algebra.X).hom := by
      rw [Category.assoc,hu,← comp_whiskerRight_assoc,hw']
      exact MonObj.one_mul A.algebra.X
    exact epi_of_epi_fac e

theorem separable [CharZero k] : IsSeparableAlgebraObject A.algebra.X :=
  let := FusionCategory.ofExisting k D.Space
  let := A.simple_regular
  Frobenius.separable_of_simple_regular k A.algebra.X

end SubgroupData
end CatLib.FusionMultiplicity.Rules.Supported

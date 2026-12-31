/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 19:52:24 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TwistedPathCoefficients

/-! # Realizing every arithmetic pentagon as a normalized recoupling -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


namespace Tree
open CategoryTheory MonoidalCategory FusionChannels FusionMultiplicity FusionMultiplicity.Rules
open Cable
attribute [local instance] RigidForm.fusion RigidForm.rigid
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1300000
variable {I M : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    {N : Rules I M} {ℓ : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
    {P : N.RigidForm ℂ}

variable {P : N.RigidForm ℂ} [BraidedCategory P.Space]
    (s : System P.Space κ) {U : P.Space} (t : Four.Lift U κ) (d : Dominates U)
    (f : FreePair) (w : PentagonWord f)

local instance simple_line (a : I) : Simple (P.line a) := GradedVec.simple_line ℂ a

def candidate : Candidate N ℂ where
  associator A B D := s.assoc f A B D
  associator_naturality a b c := s.assoc_natural f a b c
  pentagon a b c e := simple_pentagon s f t d w (P.line a) (P.line b) (P.line c) (P.line e)

theorem unit_coeff (a b r : I) (i : M) (h : N.allows a b r i) (q : FusionMultiplicity.Path I M) :
    (candidate s t d f w).forwardCoeff a N.unit b r (a,N.unitSlot,i) q =
      if q = (b,N.unitSlot,i) then 1 else 0 := by
  change N.readRight _ _ _ _ _ (component
    (s.assoc f (P.line a) (𝟙_ P.Space) (P.line b)).hom r (N.leftPath _ _ _ _ _)) = _
  rw [s.assoc_unit]
  exact (forward_entry P a N.unit b r (a,N.unitSlot,i) q).trans (P.data.triangle a b r i h q)

def modified : N.Recoupling ℂ :=
  (candidate s t d f w).extract (unit_coeff s t d f w)

theorem modified_coordinates :
    (modified s t d f w).coordinates = coordinates P (action s) f := by
  funext r
  obtain ⟨e,a,b,c,r,x,y⟩ := r
  cases e
  · change _ = (padded P a b c r (s.op (P.line a) (P.line b) (P.line c) f⁻¹⁻¹) *
      forward P.data a b c r) x y
    rw [inv_inv]
    exact forward_twisted P a b c r x y (s.op _ _ _ f)
  exact reverse_twisted P a b c r x y (s.op _ _ _ f⁻¹)

include t d in
theorem realizes : RealizesWords P (action s) :=
  fun f w => ⟨_,modified_coordinates s t d f w⟩

end Tree


end CatLib.Frobenius.Growth

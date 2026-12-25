/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 09:56:45 +08:00
-/
import papers.P1997_Davydov_TwistingMonoidalStructures.Main

/-! # Tensorators with and without a unit -/

noncomputable section
open CatLib CatLib.DavydovYetter
open CategoryTheory Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

open Twisting
variable {C D : Type*} [Category* C] [Category* D]
  {A : TensorReassociation C} {B : TensorReassociation D} {F : C ⥤ D}

example (p : A.Comparison B F) (a : Aut F) :
    a ∈ oneCycles p ↔ ∀ X Y, (p.μ X Y).hom ≫ a.asIso.hom.app (A.tensor X Y) =
      B.map (a.asIso.hom.app X) (a.asIso.hom.app Y) ≫ (p.μ X Y).hom :=
  mem_oneCycles p a

example [B.Coherent] (p : A.Comparison B F) (a : Aut (two B F))
    (h : face20 B F a * face22 p a = face23 B F a * face21 p a) : A.Comparison B F :=
  (tensoratorEquiv p).symm ⟨a,h⟩

example [MonoidalCategory C] [MonoidalCategory D] (m : F.Monoidal) :
    Quotient (unitalSetoid F) ≃ hTwo (comparison m) := unitalEquiv m

#print axioms Twisting.gaugeAction
#print axioms Twisting.gauge_equivalence
#print axioms Twisting.coordinates
#print axioms Twisting.diff_mul
#print axioms Twisting.tensorDiff_injective
#print axioms Twisting.tensorDiff_mul
#print axioms Twisting.ends_commute
#print axioms Twisting.mem_oneCycles
#print axioms Twisting.oneCycles_iff
#print axioms Twisting.face20_hom
#print axioms Twisting.face21_hom
#print axioms Twisting.face22_hom
#print axioms Twisting.face23_hom
#print axioms Twisting.twoCycle_iff
#print axioms Twisting.tensoratorEquiv
#print axioms Twisting.tensoratorEquiv_apply
#print axioms Twisting.transport
#print axioms Twisting.tensor_gauge_iff
#print axioms Twisting.twoCycle_gauge
#print axioms Twisting.hTwoEquiv
#print axioms Twisting.comparisonEquiv
#print axioms Twisting.oneCycles_iff_monoidal
#print axioms Twisting.monoidalEquiv
#print axioms Twisting.unitalSetoid_iff
#print axioms Twisting.unitalEquiv

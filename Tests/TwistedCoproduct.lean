/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 13:42:22 +08:00
-/
import papers.P1997_Davydov_TwistingMonoidalStructures.Main

/-! # Gauge isomorphisms of unnormalized twists -/

noncomputable section
open CatLib CatLib.DavydovYetter
open CategoryTheory Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

universe u
open ModuleObjects.Diagonal ModuleObjects.Diagonal.Bar
variable {k H : Type u} [CommRing k] [Ring H] [Bialgebra k H]
open scoped TensorProduct

example (x y : (H ⊗[k] H)ˣ) (a : Hˣ) (hx : TwistEquation k x) (hy : TwistEquation k y)
    (e : (a.val ⊗ₜ[k] a.val) * x.val = y.val * Coalgebra.comul (R := k) a.val) :
    letI := twistedBialgebra x hx
    letI := twistedBialgebra y hy
    Twisted x ≃ₐc[k] Twisted y := gaugeIso a hx hy e

#print axioms ModuleObjects.Diagonal.Bar.innerAut
#print axioms ModuleObjects.Diagonal.Bar.inner_fixed
#print axioms ModuleObjects.Diagonal.Bar.map_inner
#print axioms ModuleObjects.Diagonal.Bar.twistedDelta
#print axioms ModuleObjects.Diagonal.Bar.twistedDelta_apply
#print axioms ModuleObjects.Diagonal.Bar.twist_first
#print axioms ModuleObjects.Diagonal.Bar.twist_last
#print axioms ModuleObjects.Diagonal.Bar.twist_coassoc
#print axioms ModuleObjects.Diagonal.Bar.weight
#print axioms ModuleObjects.Diagonal.Bar.counits_scalar
#print axioms ModuleObjects.Diagonal.Bar.normalized_iff_weight
#print axioms ModuleObjects.Diagonal.Bar.twist_counits
#print axioms ModuleObjects.Diagonal.Bar.twistedBialgebra
#print axioms ModuleObjects.Diagonal.Bar.twisted_comul
#print axioms ModuleObjects.Diagonal.Bar.twisted_counit
#print axioms ModuleObjects.Diagonal.Bar.inner_twistedDelta
#print axioms ModuleObjects.Diagonal.Bar.gaugeIso
#print axioms ModuleObjects.Diagonal.Bar.gaugeIso_apply

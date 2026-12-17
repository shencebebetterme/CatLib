/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:32:37 +08:00
-/
import CatLib.Models.VerlindeTwo.QuotientPaths

open CatLib.VerlindeTwo CatLib.VerlindeTwo.Summand CategoryTheory
open Weight

variable {k : Type} [Field k] [CharZero k] {q : k} (hq : IsPrimitiveRoot q 8)
    (a b c d u v : Weight)

example : (channelBicone hq spin spin).IsBilimit :=
  channelIsBilimit hq spin spin

example : channelProj hq vector vector vacuum ≫ channelInc hq vector vector vacuum = 𝟙 _ := by
  have h := channel_total hq vector vector
  rw [show (Finset.univ : Finset Weight) = {vacuum,spin,vector} by decide] at h
  simpa [channelProj_zero hq vector vector spin (by decide),
    channelProj_zero hq vector vector vector (by decide)] using h

example (ha : channel a b u) (hb : channel u c d)
    (hc : channel b c v) (hd : channel a v d) :
    channelInc hq u c d ≫ appendInc hq a b c u ≫ (projectedAssoc hq a b c).hom ≫
      prependProj hq a b c v ≫ channelProj hq a v d =
        (quantumRecoupling hq).F (label a) (label b) (label c) (label d)
          (label u,(),()) (label v,(),()) • 𝟙 _ :=
  recoupling_in_quotient hq a b c d u v ha hb hc hd

#print axioms channel_retract
#print axioms channel_orthogonal
#print axioms channel_total
#print axioms channelIsBilimit
#print axioms tripleIso
#print axioms raw_associator_path
#print axioms projected_associator_path
#print axioms projected_different_outputs
#print axioms recoupling_in_quotient

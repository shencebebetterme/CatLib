/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 14:45:37 +08:00
-/
import papers.P1997_Davydov_TwistingMonoidalStructures.Main

/-! # Cohomology of actual tensor automorphisms in every degree -/

noncomputable section
open CatLib CatLib.DavydovYetter
open CategoryTheory Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

universe u
open CatLib.BimodulePowers
open scoped CatLib.BimoduleCenter
variable (k : Type u) [CommRing k]

example (R : Type u) [Ring R] [Algebra k R] (n : ℕ) :
    hSucc k R n ≃* Multiplicative (BimodulePowers.cohomology k R (n+1)) :=
  cohomologyComparison k R n

example (R : Type u) [CommRing R] [Algebra k R] :
    hZero k R ≃* Multiplicative (Amitsur.H k R 0) := Amitsur.zeroEquiv k R

example (R : Type u) [CommRing R] [Algebra k R] (n : ℕ) :
    hSucc k R n ≃* Multiplicative (Amitsur.H k R (n+1)) := Amitsur.cohomologyEquiv k R n

#print axioms Cosimplicial.Abelian.complex
#print axioms Cosimplicial.Abelian.d_apply
#print axioms Cosimplicial.Abelian.d_product
#print axioms Cosimplicial.Abelian.d_zero_iff
#print axioms Cosimplicial.Abelian.cls_succ
#print axioms Cosimplicial.GroupIso.trans
#print axioms Cosimplicial.GroupIso.cycleSubgroup
#print axioms Cosimplicial.Abelian.cycleEquiv
#print axioms Cosimplicial.Abelian.toClass_surjective
#print axioms Cosimplicial.Abelian.toClass_ker
#print axioms Cosimplicial.Abelian.zeroEquiv
#print axioms Cosimplicial.Abelian.cohomologyEquiv
#print axioms Cosimplicial.Abelian.cohomologyEquiv_mk
#print axioms BimodulePowers.centralUnits
#print axioms BimodulePowers.powerUnits
#print axioms BimodulePowers.powerUnits_apply
#print axioms BimodulePowers.powerCommutative
#print axioms BimodulePowers.zeroComparison
#print axioms BimodulePowers.cohomologyComparison
#print axioms BimodulePowers.Amitsur.full
#print axioms BimodulePowers.Amitsur.map_apply
#print axioms BimodulePowers.Amitsur.units
#print axioms BimodulePowers.Amitsur.complex
#print axioms BimodulePowers.Amitsur.H
#print axioms BimodulePowers.Amitsur.face
#print axioms BimodulePowers.Amitsur.degeneracy
#print axioms BimodulePowers.Amitsur.groupComparison
#print axioms BimodulePowers.Amitsur.zeroEquiv
#print axioms BimodulePowers.Amitsur.cohomologyEquiv

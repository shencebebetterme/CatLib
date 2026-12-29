/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:41:39 +08:00
-/
module

public import CatLib.Classification.RankFive.Integral.Candidates
public import CatLib.Classification.RankFive.Integral.UnrestrictedDimensions
public import CatLib.Classification.RankFive.Commutativity

/-! # The arithmetic sieve for integral fusion categories of rank five

The Grothendieck ring is commutative by rank. Thus both the triangular
multiplication search and the codegree trace congruence apply without a
braiding. There are six potential tables beyond the divisibility sieve.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.Integral
open CategoryTheory FusionTable
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

/-- Additional candidates when no divisibility of simple dimensions is assumed. -/
inductive Extra where
  | dim28 | dim40 | dim70 | dim120 | dim140 | dim312
  deriving DecidableEq, Fintype, Repr

def Extra.record : Extra → Record
  | .dim28 => ⟨⟨1,1,3,4⟩,⟨2,1,3,4⟩,⟨1,0,0,0,0,0,0,1,0,1,1,0,0,1,0,1,2,0,3,1⟩⟩
  | .dim40 => ⟨⟨1,2,3,5⟩,⟨1,2,3,4⟩,⟨0,0,0,0,1,0,0,1,0,1,1,0,0,2,0,2,1,0,3,2⟩⟩
  | .dim70 => ⟨⟨1,4,4,6⟩,⟨1,3,2,4⟩,⟨0,0,0,0,0,1,0,0,0,1,0,1,2,1,1,2,0,2,2,3⟩⟩
  | .dim120 => ⟨⟨1,1,6,9⟩,⟨2,1,3,4⟩,⟨1,0,0,0,0,0,0,1,0,1,1,0,0,1,0,1,1,3,4,6⟩⟩
  | .dim140 => ⟨⟨1,5,7,8⟩,⟨1,2,3,4⟩,⟨0,0,0,0,1,0,0,1,0,1,0,1,2,2,2,2,3,2,4,3⟩⟩
  | .dim312 => ⟨⟨1,2,9,15⟩,⟨1,2,3,4⟩,⟨0,0,0,0,1,0,0,1,0,1,1,0,0,2,0,2,0,5,6,11⟩⟩

private def check (p : Profile) : Bool :=
  flips.all fun u =>
    if p.a = p.dims u.a ∧ p.b = p.dims u.b ∧ p.c = p.dims u.c ∧ p.d = p.dims u.d then
      (solve p u).all fun x =>
        decide (∃ a : Extra, Record.mk p u x = a.record) ||
          decide (((x.rule u).codegreeMatrix ^ 4).trace % 3 ≠
            ((x.rule u).codegreeMatrix ^ 2).trace % 3)
    else true

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 5000 in
private theorem verified : extraProfiles.all check = true := by decide +kernel

theorem extra_cases {p : Profile} {u : Flip} {x : Cube} {A : Prop}
    (h : Labelled p u x A) (hp : p ∈ extraProfiles)
    (tr : ((x.rule u).codegreeMatrix ^ 4).trace % 3 = ((x.rule u).codegreeMatrix ^ 2).trace % 3) :
    ∃ a : Extra, Record.mk p u x = a.record := by
  have test := List.all_eq_true.mp (List.all_eq_true.mp verified p hp) u h.flip
  have ok : p.a = p.dims u.a ∧ p.b = p.dims u.b ∧ p.c = p.dims u.c ∧ p.d = p.dims u.d :=
    ⟨(h.dual 1).symm,(h.dual 2).symm,(h.dual 3).symm,(h.dual 4).symm⟩
  rw [ite_eq_left ok] at test
  have w := List.all_eq_true.mp test x h.entries
  simp only [Bool.or_eq_true,decide_eq_true_eq] at w
  exact w.resolve_right (fun k => k tr)

variable {C : Type*} [Category* C] [FusionCategory ℂ C]

/-- The ordinary integral sieve, with all residual cases presented as explicit tables. -/
theorem unrestricted_sieve [Fintype (SimpleClass C)] (rank : Fintype.card (SimpleClass C) = 5)
    (int : IsIntegralFusion (C := C) ℂ) :
    (∃ m ∈ integralTensorModels, Relabels (categoryRule ℂ C) (table m)) ∨
    (∃ q, Nonempty (Witness C q)) ∨ ∃ a : Extra, Nonempty (Numbered C a.record) := by
  obtain ⟨p,u,x,e,h,unit,tab,dim,total⟩ :=
    exists_ordered (Nat.card_eq_fintype_card.trans rank) (multiplicity_comm rank) int
  obtain ⟨ha,ab,bc,cd,mem⟩ := h.profile
  have tr := Codegree.trace_four_mod_three_of_commute (grothendieck_comm rank)
    (int.isWeaklyIntegral ℂ) e
  rw [tab] at tr
  rcases possible_profile_of_solve ha ab bc cd mem h.flip h.dual h.entries with old|extra
  · rcases cases_of_labelled (h.withProfile old) unit tab dim total tr with ⟨m,rel,reg⟩|rare
    · refine .inl ⟨m,?_,rel⟩
      apply (mem_integralTensorModels _).mpr
      rcases reg with ⟨j,rfl,_⟩|a
      · exact .inl ⟨j,rfl⟩
      · exact .inr a
    · exact .inr (.inl rare)
  · obtain ⟨a,eq⟩ := extra_cases h extra tr
    exact .inr (.inr ⟨a,Numbered.of_eq h unit tab dim total eq⟩)

end CatLib.RankFive.Integral

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:08:33 +08:00
-/
module

public import CatLib.FusionCategory.GoodReduction.SevenLocal
public import CatLib.GroupTheory.AssociatorCycle
public import CatLib.FusionCategory.GoodReduction.PointedLift

/-! # A nonliftable cyclic associator

For the cyclic group of order three use the carry cocycle with value
`2` in the residue field of order seven. Its cyclic product is `2`.
Every integral model over ℤ₍₇₎ would give a rational cube root of unity
reducing to this element, even after a change of tensorator and labels.
-/

@[expose] public section
noncomputable section
namespace CatLib.LiftingExample
open CategoryTheory
set_option maxHeartbeats 900000

abbrev C₃ := Multiplicative (ZMod 3)

def generator : C₃ := Multiplicative.ofAdd 1

theorem group_card : Fintype.card C₃ = 3 := by
  change Fintype.card (ZMod 3) = 3
  exact ZMod.card 3

def root : Residueˣ := ⟨2,4,by decide,by decide⟩

/-- When adding the last two residues produces a carry, raise the
chosen root of unity to the first degree. -/
def carry (a b c : C₃) : Residueˣ :=
  if 3 ≤ b.toAdd.val + c.toAdd.val then root ^ a.toAdd.val else 1

set_option maxRecDepth 5000 in
theorem carry_cocycle : IsAssociatorCocycle carry := by
  unfold IsAssociatorCocycle
  decide +kernel

def special : PointedForm Residue C₃ := ⟨carry,carry_cocycle⟩

theorem cycle_generator : associatorCycle carry generator = root := by
  have elems : (Finset.univ : Finset C₃) = {1,generator,generator*generator} := by decide +kernel
  rw [associatorCycle,elems]
  rw [Finset.prod_insert (by decide),Finset.prod_insert (by decide),Finset.prod_singleton]
  decide +kernel

theorem no_cocycle_lift (η : C₃ → C₃ → C₃ → Baseˣ) (hη : IsAssociatorCocycle η) :
    ¬ AssociatorCohomologous carry (fun a b c => Units.map reduction.toMonoidHom (η a b c)) := by
  rintro ⟨j,hj⟩
  have h := hη.cycle_pow_card generator
  rw [group_card] at h
  have eq := hj.cycle_eq generator
  rw [cycle_generator,associatorCycle_map,cube_root _ h,map_one] at eq
  exact (by decide : root ≠ 1) eq

/-- No pointed integral lift exists, even if the equivalence is allowed
to relabel the group or change all vertex bases. -/
theorem no_pointed_lift {G : Type} [Group G] (A : PointedForm Base G) :
    ¬ ∃ e : TwistedGradedVec carry carry_cocycle ≌ A.Fiber reduction,
      e.functor.Linear Residue ∧ Nonempty e.functor.Monoidal := by
  intro h
  obtain ⟨g,hg⟩ := (TwistedGradedVec.equivalent_iff_groupIso_cohomologyClass
    carry_cocycle (A.map reduction).pentagon).mp h
  exact no_cocycle_lift _ (A.pentagon.comap g.toMonoidHom)
    ((carry_cocycle.cohomologyClass_eq_iff ((A.map reduction).pentagon.comap g.toMonoidHom)).mp hg)

end CatLib.LiftingExample

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 21:13:50 +08:00
-/
module

public import CatLib.FusionCategory.Braid.AdjointTriple
public import CatLib.FusionCategory.Grading.Nilpotence

/-! # Nilpotence or a common stabilizer of order two -/

@[expose] public section
noncomputable section
namespace CatLib.DegreeTwo
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [BraidedFusionCategory k C]
attribute [local instance] Abelian.hasFiniteBiproducts
local notation "I" => SimpleClass C
local notation "d" => (fun i : I => fusionFPDim k (SimpleClass.rep i))
local notation "e" => fusionUnitClass (C := C) k
local notation "B" => fusionBasedRingData (C := C) k
local notation "P" => ClosedSimpleClasses.invertibles k C

variable (s : Small k C) [Fintype (SimpleClass C)]

theorem support_closed (S : ClosedSimpleClasses k C) : (B).IsClosedSupport S.mem where
  unit := by
    intro i t
    change (fusionClassBasis k).repr 1 i ≠ 0 at t
    rw [← fusionClassBasis_unit k, Module.Basis.repr_self, Finsupp.single_apply] at t
    obtain rfl : fusionUnitClass k = i := by split at t <;> simp_all
    exact S.unit
  dual := fun {i} h => S.dual i h
  mul := by
    intro i j l hi hj a
    exact S.mul i j l hi hj (Nat.pos_iff_ne_zero.mp
      (Module.finrank_pos_iff_exists_ne_zero.mpr ((fusion_coeff_ne_zero_iff k i j l).mp a)))

/-- If each noninvertible generator of the adjoint subcategory has
pointed adjoint product, the upper central series stops in at most three steps. -/
theorem nilpotent (h : ∀ i a b : SimpleClass C, contains k i a → contains k a b →
    IsTensorInvertible b.rep) : IsNilpotentFusion C := by
  have cl := support_closed (P)
  have second : (B).upperCentralSeries 2 ⊆ (P).mem := by
    apply (B).generated_subset cl
    rintro b ⟨a,ha,hb⟩
    have t : ∀ l, (B).Occurs a ((B).dual a) l → (P).mem l := by
      refine (B).generated_subset ((B).closed_commutator_generators (fusionClassBasis_comm k) cl)
        (S := {l | ∃ i ∈ Set.univ, (B).Occurs i ((B).dual i) l}) ?_ ha
      rintro l ⟨i,_,hi⟩ j hj
      exact h i l j hi hj
    exact t b hb
  refine ⟨3,fun X => ⟨?_,units_le_upperCentral 3 X⟩⟩
  change tensorUpperCentral 3 X → IsSumOfTensorUnits X
  rw [← tensorSerreClosure_unit k]
  intro hx Q hQ ser gen
  apply hx Q hQ ser
  rintro Y ⟨Z,hZ,sZ,⟨u⟩⟩
  rw [tensorUpperCentral_support k C] at hZ
  have inv : IsTensorInvertible Z := by
    have mem : (P).property Z := fun i hi => second (hZ i hi)
    exact ((P).simple_rep (SimpleClass.of Z) |>.mp
      ((P).isTensor.of_iso (SimpleClass.repOfIso Z).symm mem) : IsTensorInvertible _).of_iso
      (SimpleClass.repOfIso Z)
  obtain ⟨_, _⟩ := inv.pairing_isIso (Zᘁ : C)
  exact hQ.of_iso (asIso (η_ Z (Zᘁ : C)) ≪≫ u.symm) hQ.unit

theorem noninv_parent {i a : SimpleClass C} (hi : contains k i a)
    (ha : ¬ IsTensorInvertible a.rep) : ¬ IsTensorInvertible i.rep :=
  fun inv => ha ((support_closed (P)).mul (i := i) (j := (B).dual i) inv ((P).dual i inv) hi)

include s in
/-- Outside the nilpotent case choose XX* containing A such that AA*
also has a noninvertible constituent. The nonunit invertible g of XX*
then fixes every noninvertible Y. Otherwise YY* shares A with XX*,
giving two distinct nonunit invertibles in AA*. -/
theorem common_stabilizer (notnil : ¬ IsNilpotentFusion C) :
    ∃ i a g : SimpleClass C, ¬ IsTensorInvertible i.rep ∧ ¬ IsTensorInvertible a.rep ∧
      contains k i a ∧ IsTensorInvertible g.rep ∧ g ≠ e ∧ contains k i g ∧
      ∀ j : SimpleClass C, ¬ IsTensorInvertible j.rep → contains k j g := by
  have hn := mt (nilpotent (k := k) (C := C)) notnil
  push Not at hn
  obtain ⟨i,a,b,aX,bA,hb⟩ := hn
  have ha := noninv_parent bA hb
  have hi := noninv_parent aX ha
  obtain ⟨g,hg,ng,gX⟩ := exists_inv s hi
  refine ⟨i,a,g,hi,ha,aX,hg,ng,gX,?_⟩
  intro j hj
  obtain ⟨l,nl,lX,lY⟩ := intersection s hi hj
  rcases triple s ha aX hg ng gX lX with hu|hu|hu
  · exact (nl hu).elim
  · exact hu ▸ lY
  subst l
  obtain ⟨t,ht,nt,tY⟩ := exists_inv s hj
  have gA := fixes_constituent s hi ha aX hg gX
  have tA := fixes_constituent s hj ha lY ht tY
  rcases triple s hb bA hg ng gA tA with u|u|u
  · exact (nt u).elim
  · exact u ▸ tY
  · exact (hb (u ▸ ht)).elim

end CatLib.DegreeTwo

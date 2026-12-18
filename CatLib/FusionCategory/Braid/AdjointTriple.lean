/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 21:12:29 +08:00
-/
module

public import CatLib.FusionCategory.Braid.Intersection

/-! # Adjoint products with one noninvertible constituent -/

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

omit [Fintype (SimpleClass C)] in
theorem unit_inv : IsTensorInvertible (e).rep := (P).unit

include s in
theorem exists_inv {i : SimpleClass C} (hi : ¬ IsTensorInvertible i.rep) :
    ∃ g : SimpleClass C, IsTensorInvertible g.rep ∧ g ≠ e ∧ contains k i g := by
  let D (j : I) : ℕ := if IsTensorInvertible j.rep then 1 else 2
  have val (j : I) : d j = D j := by
    dsimp only [D]; split
    · rw [fusionFPDim_rep_of_invertible k j ‹_›,Nat.cast_one]
    · simp only [two s (i := j) ‹_›]; norm_num
  obtain ⟨g,hg,_,ne,occ⟩ := CommonDivisor.exists_neutral D val (q := 2) (by decide)
    (by intro j hj; simp [D,hj]) hi
  refine ⟨g,hg,ne,?_⟩
  change (B).coeff i (fusionDualClass k i) g ≠ 0
  unfold PositiveBasis.coeff
  rw [show (B).basis i * (B).basis (fusionDualClass k i) = _ from fusionClassBasis_comm k _ _]
  exact occ

include s in
private theorem weight_bound (i : SimpleClass C) (S : Finset I) (sub : ∀ l ∈ S, contains k i l) :
    ∑ l ∈ S, d l ≤ 4 := by
  let f (l : I) := realFusionMatrix k i l (fusionDualClass k i) * d l
  have le : ∑ l ∈ S, d l ≤ ∑ l ∈ S, f l := by
    apply Finset.sum_le_sum
    intro l hl
    exact le_mul_of_one_le_left (fusionFPDim_rep_pos k l).le (one_le_entry (sub l hl))
  have mono : ∑ l ∈ S, f l ≤ ∑ l, f l := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    intro l _ _
    exact mul_nonneg (Nat.cast_nonneg (fusionMatrix k i.rep l (fusionDualClass k i)))
      (fusionFPDim_rep_pos k l).le
  refine (le.trans mono).trans ?_
  unfold f
  rw [fpDim_mul_simple,fpDim_dualClass]
  dsimp only
  rcases s i with t|t <;> rw [t] <;> norm_num

include s in
/-- Once a noninvertible occurs in XX*, there is room only for it,
the unit and one more invertible. -/
theorem triple {i a g : SimpleClass C} (ha : ¬ IsTensorInvertible a.rep)
    (aX : contains k i a) (hg : IsTensorInvertible g.rep) (ng : g ≠ e) (gX : contains k i g)
    {b : SimpleClass C} (bX : contains k i b) : b = e ∨ b = g ∨ b = a := by
  have au : a ≠ e := fun he => ha (he.symm ▸ unit_inv (k := k))
  have ag : a ≠ g := fun he => ha (he.symm ▸ hg)
  by_contra! ne
  have t := weight_bound s i {b,a,g,e} (by
    intro l hl
    simp only [Finset.mem_insert,Finset.mem_singleton] at hl
    rcases hl with rfl|rfl|rfl|rfl
    · exact bX
    · exact aX
    · exact gX
    · exact unit_contains _)
  simp only [Finset.sum_insert (by simp [ne.1,ne.2.1,ne.2.2] : b ∉ ({a,g,e} : Finset I)),
    Finset.sum_insert (by simp [ag,au] : a ∉ ({g,e} : Finset I)),
    Finset.sum_insert (by simp [ng] : g ∉ ({e} : Finset I)), Finset.sum_singleton,
    two s ha,fusionFPDim_rep_of_invertible k g hg,
    fusionFPDim_rep_of_invertible k (e) (unit_inv (k := k))] at t
  linarith [fusionFPDim_rep_pos k b]

include s in
theorem unique_noninv {i a b : SimpleClass C} (hi : ¬ IsTensorInvertible i.rep)
    (ha : ¬ IsTensorInvertible a.rep) (aX : contains k i a)
    (hb : ¬ IsTensorInvertible b.rep) (bX : contains k i b) : b = a := by
  obtain ⟨g,hg,ng,gX⟩ := exists_inv s hi
  rcases triple s ha aX hg ng gX bX with h|h|h
  · exact (hb (h.symm ▸ unit_inv (k := k))).elim
  · exact (hb (h.symm ▸ hg)).elim
  · exact h

include s in
theorem fixes_constituent {i a g : SimpleClass C} (hi : ¬ IsTensorInvertible i.rep)
    (ha : ¬ IsTensorInvertible a.rep) (aX : contains k i a)
    (hg : IsTensorInvertible g.rep) (gX : contains k i g) : contains k a g := by
  obtain ⟨E⟩ := (invertible_occurs_dual_iff k hg i).mp gX
  let := hg.isEquivalence_tensorLeft
  let : Simple (g.rep ⊗ a.rep) := simple_obj (tensorLeft g.rep) a.rep
  let b := SimpleClass.of (g.rep ⊗ a.rep)
  let u : b.rep ≅ g.rep ⊗ a.rep := SimpleClass.repOfIso _
  have hb : ¬ IsTensorInvertible b.rep := by
    intro t
    have eq := fusionFPDim_iso k u
    simp only [fusionFPDim_rep_of_invertible k b t,fusionFPDim_tensor,
      fusionFPDim_rep_of_invertible k g hg,two s ha] at eq
    norm_num at eq
  have bX : contains k i b := by
    obtain ⟨f,hf⟩ := (fusion_coeff_dual_ne_zero_iff k i a).mp aX
    let v := (α_ g.rep i.rep (i.repᘁ : C)).symm ≪≫ whiskerRightIso E _
    refine (fusion_coeff_dual_ne_zero_iff k i b).mpr ⟨u.hom ≫ g.rep ◁ f ≫ v.hom,?_⟩
    intro hz
    apply hf
    apply (tensorLeft g.rep).map_injective
    apply (cancel_epi u.hom).mp
    apply (cancel_mono v.hom).mp
    simpa using hz
  have same := unique_noninv s hi ha aX hb bX
  exact (invertible_occurs_dual_iff k hg a).mpr ⟨u.symm ≪≫ eqToIso (congrArg SimpleClass.rep same)⟩

end CatLib.DegreeTwo

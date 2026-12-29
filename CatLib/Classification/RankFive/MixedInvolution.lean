/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:49:09 +08:00
-/
module

public import CatLib.FusionCategory.Grading.SmallOrbits
public import CatLib.FusionCategory.Grading.PrimeStabilizer
public import CatLib.FusionCategory.Grading.TambaraYamagamiUnits

/-!
# The mixed action of an involution in rank five

When the nonidentity invertible moves a noninvertible simple there is
one fixed simple and one orbit of length two outside the pointed part.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive
open CategoryTheory MonoidalCategory ClosedSimpleClasses
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 700000

section
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "P" => invertibles ℂ C
local notation "B" => fusionBasedRingData (C := C) ℂ
local notation "U" => fusionUnitClass (C := C) ℂ
variable (C) in
/-- A numbering with the action of the invertible given by (01)(34). -/
structure InvolutionOrbit where
  label : Fin 5 ≃ SimpleClass C
  unit : label 0 = fusionUnitClass ℂ
  inv : ∀ i, IsTensorInvertible (label i).rep ↔ i = 0 ∨ i = 1
  fixed : Nonempty ((label 1).rep ⊗ (label 2).rep ≅ (label 2).rep)
  swap : Nonempty ((label 1).rep ⊗ (label 3).rep ≅ (label 4).rep)

namespace InvolutionOrbit

private theorem product {g : I} (hg : IsTensorInvertible g.rep) {i j : I}
    (occ : (B).Occurs g i j) : Nonempty (g.rep ⊗ i.rep ≅ j.rep) := by
  let := hg.isEquivalence_tensorLeft
  let : Simple (g.rep ⊗ i.rep) := simple_obj (tensorLeft g.rep) i.rep
  obtain ⟨f,hf⟩ := (fusion_coeff_ne_zero_iff ℂ _ _ _).mp occ
  let := isIso_of_hom_simple hf
  exact ⟨(asIso f).symm⟩

/-- Recover the numbering from a single nontrivial orbit. -/
theorem of_move (rank : Fintype.card I = 5) (size : (P).fpDim = 2)
    (y : I) (yn : ¬ IsTensorInvertible y.rep) (move : ¬ (P) ≤ leftStabilizer ℂ y.rep) :
    Nonempty (InvolutionOrbit C) := by
  have bad : ∃ g, (P).mem g ∧ ¬ (leftStabilizer ℂ y.rep).mem g := by
    by_contra! good
    exact move (fun ⦃i⦄ h => good i h)
  obtain ⟨g,hg,gm⟩ := bad
  have ng : g ≠ U := fun h => gm (h.symm ▸ (leftStabilizer ℂ y.rep).unit)
  have pts : Finset.univ.filter (P).mem = {U,g} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff,Finset.mem_filter,Finset.mem_univ]
      exact ⟨⟨trivial,(P).unit⟩,trivial,hg⟩
    · have eq := (fpDim_eq_card_of_invertible ℂ (P) (fun _ h => h)).symm.trans size
      rw [Finset.card_pair ng.symm]
      exact le_of_eq (by exact_mod_cast eq)
  have all (i : I) : (P).mem i ↔ i = U ∨ i = g := by
    simpa using Finset.ext_iff.mp pts i
  have dual : (B).dual g = g := by
    apply ((all _).mp ((P).dual g hg)).resolve_left
    intro e
    have h : (B).Occurs g ((B).dual g) U := ((B).coeff_dual_unit (fusionClassBasis_unit ℂ) g).trans_ne one_ne_zero
    change (B).dual g = U at e
    rw [e] at h
    exact ng (((B).occurs_unit_right (fusionClassBasis_unit ℂ) _ _).mp h)
  have back {a b : I} (h : (B).Occurs g a b) : (B).Occurs g b a := by
    simpa only [dual] using ((B).occurs_left_dual ..).mp h
  let z := translate ℂ g y
  have gy : (B).Occurs g y z := translate_occurs ℂ g y
  have zn : ¬ (P).mem z := translate_nonunit hg yn
  have zy : z ≠ y := by
    intro e
    rw [e] at gy
    exact gm ⟨hg,product hg gy⟩
  have hy := not_or.mp (mt (all y).mpr yn)
  have hz := not_or.mp (mt (all z).mpr zn)
  have left : ({U,g,y,z} : Finset I).card < (Finset.univ : Finset I).card := by
    rw [Finset.card_univ,rank]
    exact lt_of_le_of_lt (Finset.card_le_four) (by decide)
  obtain ⟨x,_,hx⟩ := Finset.exists_mem_notMem_of_card_lt_card left
  simp at hx
  let f : Fin 5 → I := ![U,g,x,y,z]
  have inj : Function.Injective f := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [f] at h ⊢ <;> grind only
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj,by simp [rank]⟩)
  have inv (i : Fin 5) : IsTensorInvertible (e i).rep ↔ i = 0 ∨ i = 1 := by
    change (P).mem (e i) ↔ _
    rw [all]
    change e i = e 0 ∨ e i = e 1 ↔ _
    simp
  refine ⟨⟨e,rfl,inv,?_,product hg gy⟩⟩
  have xn : ¬ (P).mem x := fun h => (show ¬ (2 : Fin 5) = 0 ∧ ¬ (2 : Fin 5) = 1 by decide) |>.elim
    (fun n0 n1 => ((inv 2).mp h).elim n0 n1)
  have t := translate_occurs ℂ g x
  have nn := translate_nonunit hg xn
  obtain ⟨i,eq⟩ := e.surjective (translate ℂ g x)
  rw [← eq] at t nn
  have non := mt (inv i).mpr nn
  fin_cases i
  · exact (non (by decide)).elim
  · exact (non (by decide)).elim
  · exact product hg t
  · exact (hx.2.2.2 ((translate_eq ℂ hg (back t)).symm.trans (translate_eq ℂ hg gy))).elim
  · exact (hx.2.2.1 ((translate_eq ℂ hg (back t)).symm.trans (translate_eq ℂ hg (back gy)))).elim

variable (m : InvolutionOrbit C)

omit [Fintype I] in
theorem point : IsTensorInvertible (m.label 1).rep := (m.inv 1).mpr (by decide)

omit [Fintype I] in
theorem stabilizer : (P) ≤ leftStabilizer ℂ (m.label 2).rep := by
  intro i hi
  obtain ⟨j,rfl⟩ := m.label.surjective i
  rcases (m.inv j).mp hi with rfl | rfl
  · rw [m.unit]; exact (leftStabilizer ℂ _).unit
  · exact ⟨m.point,m.fixed⟩


set_option quotPrecheck false
local notation "L" => m.label
local notation "X" => ((L) 2).rep
local notation "Y" => ((L) 3).rep
local notation "W" => ((L) 4).rep

include m in
theorem pointed_dimension : (P).fpDim = 2 := by
  rw [fpDim_eq_sum,Finset.sum_filter,← Equiv.sum_comp (L)]
  have h (i : Fin 5) : (P).mem ((L) i) ↔ i = 0 ∨ i = 1 := m.inv i
  simp_rw [h]
  norm_num [Fin.sum_univ_five,
    fusionFPDim_rep_of_invertible ℂ ((L) 0) ((m.inv 0).mpr (by decide)),
    fusionFPDim_rep_of_invertible ℂ ((L) 1) m.point]

omit [Fintype (SimpleClass C)] in
theorem swap_dimension : fusionFPDim ℂ W = fusionFPDim ℂ Y := by
  rw [← fusionFPDim_iso ℂ m.swap.some,fusionFPDim_tensor,
    fusionFPDim_rep_of_invertible ℂ ((L) 1) m.point,one_mul]

omit [Fintype (SimpleClass C)] in
theorem total :
    fusionGlobalFPDim (C := C) ℂ =
      2 + fusionFPDim ℂ X ^ 2 + 2 * fusionFPDim ℂ Y ^ 2 := by
  rw [fusionGlobalFPDim_numbering ℂ (L), Fin.sum_univ_five,
    fusionFPDim_rep_of_invertible ℂ ((L) 0) ((m.inv 0).mpr (by decide)),
    fusionFPDim_rep_of_invertible ℂ ((L) 1) m.point,m.swap_dimension]
  ring

omit [Fintype (SimpleClass C)] in
theorem large (i : Fin 5) (hi : ¬ (i = 0 ∨ i = 1)) :
    1 < fusionFPDim ℂ ((L) i).rep := by
  have h := one_le_fusionFPDim_sq ℂ ((L) i)
  have ne : fusionFPDim ℂ ((L) i).rep ^ 2 ≠ 1 := by
    intro e
    exact hi ((m.inv i).mp (tensorInvertible_of_fusionFPDim_sq ℂ _ e))
  nlinarith [lt_of_le_of_ne h ne.symm,fusionFPDim_rep_pos ℂ ((L) i)]

omit [Fintype I] in
theorem moving_large : 1 < fusionFPDim ℂ Y := m.large 3 (by decide)

omit [Fintype I] in
theorem fixed_large : 1 < fusionFPDim ℂ X := m.large 2 (by decide)

theorem point_square : Nonempty (((L) 1).rep ⊗ ((L) 1).rep ≅ ((L) 0).rep) := by
  have d : (B).dual ((L) 1) = (L) 1 := by
    let u := (L).symm ((B).dual ((L) 1))
    have inv : IsTensorInvertible ((L) u).rep := by
      simp only [u,Equiv.apply_symm_apply]
      exact (P).dual _ m.point
    have e : (L) u = (B).dual ((L) 1) := (L).apply_symm_apply _
    rcases (m.inv u).mp inv with h | h
    · rw [h,m.unit] at e
      have f := (B).coeff_dual_unit (fusionClassBasis_unit ℂ) ((L) 1)
      rw [← e] at f
      have one := ((B).occurs_unit_right (fusionClassBasis_unit ℂ) _ _).mp
        (f.trans_ne one_ne_zero)
      exact ((show (1 : Fin 5) ≠ 0 by decide)
        ((L).injective (one.trans m.unit.symm))).elim
    · rw [h] at e
      exact e.symm
  apply product m.point
  have f := (B).coeff_dual_unit (fusionClassBasis_unit ℂ) ((L) 1)
  rw [d] at f
  rw [m.unit]
  exact f.trans_ne one_ne_zero

/-- The categorical formulation in terms of the order of the Picard group. -/
theorem of_not_fixed (rank : Fintype.card I = 5) (unitOrder : Nat.card (Skeleton C)ˣ = 2)
    (nf : ¬ ∀ i : I, ¬ IsTensorInvertible i.rep → (P) ≤ leftStabilizer ℂ i.rep) :
    Nonempty (InvolutionOrbit C) := by
  push Not at nf
  obtain ⟨i,hi,move⟩ := nf
  apply of_move rank _ i hi move
  rw [HasTambaraYamagamiRules.pointed_dimension,unitOrder]
  norm_num

end InvolutionOrbit
end

section
variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C] [Fintype (SimpleClass C)]

local notation "I" => SimpleClass C
local notation "P" => invertibles ℂ C
set_option quotPrecheck false
local notation "Z" => (⊤ : ClosedSimpleClasses ℂ C).centralizer

variable (C) in
/-- The same action when the two invertible objects are transparent. -/
structure MixedInvolution extends InvolutionOrbit C where
  central : invertibles ℂ C ≤ (⊤ : ClosedSimpleClasses ℂ C).centralizer

namespace MixedInvolution

/-- Recover the transparent numbering from a single nontrivial orbit. -/
theorem of_move (rank : Fintype.card I = 5) (size : (P).fpDim = 2) (central : (P) ≤ Z)
    (y : I) (yn : ¬ IsTensorInvertible y.rep) (move : ¬ (P) ≤ leftStabilizer ℂ y.rep) :
    Nonempty (MixedInvolution C) := by
  obtain ⟨m⟩ := InvolutionOrbit.of_move rank size y yn move
  exact ⟨⟨m,central⟩⟩

end MixedInvolution
end
end CatLib.RankFive

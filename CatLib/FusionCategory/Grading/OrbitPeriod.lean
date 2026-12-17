/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 00:26:37 +08:00
-/
module

public import CatLib.FusionCategory.Grading.NilpotentSubcategory
public import CatLib.FusionCategory.Deligne.PairLabels
public import Mathlib.Dynamics.PeriodicPts.Defs

/-! # Periods of maps commuting with a nilpotent fusion action -/

@[expose] public section
noncomputable section
namespace CatLib.ClosedSimpleClasses
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {k C : Type*} [Field k] [IsAlgClosed k] [Category* C]
  [FusionCategory k C] [Fintype (SimpleClass C)]
local notation "Sub" => ClosedSimpleClasses k C
variable (nil : IsNilpotentFusion C)
local notation "I" => SimpleClass C
local notation "B" => fusionBasedRingData (C := C) k
attribute [local instance] fusionCategory

/-- An endomap of the ambient labels intertwines the action on supports. -/
def Intertwines (S : Sub) (σ : I → I) : Prop :=
  ∀ ⦃a i j⦄, S.mem a → (B).Occurs a i j → (B).Occurs a (σ i) (σ j)

theorem Intertwines.iterate {S : Sub} {σ : I → I} (h : S.Intertwines σ) (n : ℕ) :
    S.Intertwines σ^[n] := by
  intro a i j ha e
  induction n with
  | zero => exact e
  | succ n ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply']; exact h ha ih

theorem iterate_constituent (S : Sub) [Fintype (SimpleClass S.Category)]
    {G : Type*} [Group G] (d : FusionGrading k S.Category G)
    (σ : I → I) (comm : S.Intertwines σ) {i a : I} (ha : S.mem a) (step : (B).Occurs a i (σ i))
    (n : ℕ) : ∃ b, ∃ hb : S.mem b, (B).Occurs b i (σ^[n] i) ∧
      d.degree (S.simpleEquiv.symm ⟨b,hb⟩) = d.degree (S.simpleEquiv.symm ⟨a,ha⟩) ^ n := by
  induction n with
  | zero =>
    refine ⟨fusionUnitClass k,S.unit,((B).occurs_unit_left (fusionClassBasis_unit k) _ _).mpr rfl,?_⟩
    have e : S.simpleEquiv (fusionUnitClass k) = ⟨fusionUnitClass k,S.unit⟩ := Subtype.ext S.unit_label
    rw [← e,Equiv.symm_apply_apply,d.degree_unit,pow_zero]
  | succ n ih =>
    obtain ⟨b,hb,f,val⟩ := ih
    rw [Function.iterate_succ_apply]
    obtain ⟨c,r,s⟩ := ((B).occurs_assoc a b i _).mpr ⟨_,f,comm.iterate n ha step⟩
    have m := (fusion_occurs_iff k _ _ _).mp r
    refine ⟨c,S.mul _ _ _ ha hb m,s,?_⟩
    refine (S.degree_mul d ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,S.mul _ _ _ ha hb m⟩ m).trans ?_
    dsimp only
    rw [val,pow_succ']

include nil in
/-- If σ commutes with tensoring by S and σ(i) occurs in S ⊗ i, the
period of i divides the order of S. Descend along the universal gradings. -/
theorem orbit_period (S : Sub) (σ : I → I) (comm : S.Intertwines σ) (i : I)
    (step : ∃ a, S.mem a ∧ (B).Occurs a i (σ i)) :
    Function.IsPeriodicPt σ S.natOrder i := by
  let : Finite (Sub) := Finite.of_injective (fun A : Sub => (A : Set (I))) SetLike.coe_injective
  induction S using WellFoundedLT.induction generalizing σ with
  | ind S ih =>
    obtain ⟨a,ha,h⟩ := step
    let := SimpleClass.fintype k S.Category
    let U := fusionUniversalGradingGroup k S.Category
    cases subsingleton_or_nontrivial U
    case inl =>
      have e : S = trivial k := by
        apply le_antisymm _ S.trivial_le
        apply (S.property_le_iff _).mp
        rw [S.property_eq_units_of_trivial_grading nil]
        exact fun X hx => (trivial_property X).mpr hx
      rw [e] at ha ⊢
      rw [natOrder_trivial]
      rw [show a = fusionUnitClass k from ha] at h
      exact (((B).occurs_unit_left (fusionClassBasis_unit k) _ _).mp h).symm
    case inr =>
      let : Finite U := fusionUniversalGradingGroup_finite k S.Category
      let := Fintype.ofFinite U
      let d := fusionUniversalGrading k S.Category
      let T := S.neutralLabels d
      have sub : T ≤ S := fun _ u => u.1
      have e : S.natOrder = Fintype.card U * T.natOrder := by
        have v := S.neutral_fpDim d (fusionUniversalGrading_faithful k S.Category)
        rw [← natOrder_cast nil,← natOrder_cast nil] at v
        exact_mod_cast v
      have lt : T < S := lt_of_le_of_ne sub fun eq =>
        (lt_mul_of_one_lt_left (natOrder_pos nil T) Fintype.one_lt_card).ne
          ((congrArg natOrder eq).trans e)
      obtain ⟨b,hb,f,val⟩ := S.iterate_constituent d σ comm ha h (Fintype.card U)
      change σ^[S.natOrder] i = i
      rw [e,Function.iterate_mul]
      exact ih T lt _ (fun _ _ _ ha => comm.iterate _ (sub ha))
        ⟨b,⟨hb,val.trans pow_card_eq_one⟩,f⟩

end CatLib.ClosedSimpleClasses

/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.FusionCategory.MugerRank
public import CatLib.Classification.Modular.Categorical
public import CatLib.Classification.Modular.TwoLabels

@[expose] public section

/-! # A primality test in rank four -/

noncomputable section
namespace CatLib

open CategoryTheory FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    {r : RibbonStructure C}

/-- A closed modular pair forces a self-dual simple. If its square omits
that simple, the braiding on the pair is semionic. The ambient rank is arbitrary. -/
theorem ClosedSimpleClasses.modular_pair [Fintype (SimpleClass C)]
    (S : ClosedSimpleClasses ℂ C) (hs : (r.pullback S.property.ι).IsModular ℂ)
    (y : SimpleClass C) (hy : y ≠ fusionUnitClass ℂ)
    (iff : ∀ z, S.mem z ↔ z = fusionUnitClass ℂ ∨ z = y) :
    fusionDualClass ℂ y = y ∧
      (∀ z, categoryRule ℂ C y y z ≠ 0 → z = fusionUnitClass ℂ ∨ z = y) ∧
      (categoryRule ℂ C y y y = 0 → twistScalar ℂ r y ^ 2 = -1) := by
  classical
  let u : SimpleClass C := fusionUnitClass ℂ
  have det := (S.pullback_isModular_iff_det r {u,y} (by simp [iff,u])).mp hs
  have my : S.mem y := (iff y).mpr (Or.inr rfl)
  have dual : fusionDualClass ℂ y = y := by
    refine ((iff _).mp (S.dual _ my)).resolve_left (fun e => hy ?_)
    rw [← fusionDualClass_involutive ℂ y, e]
    exact fusionDualClass_unit ℂ
  have mul (z) (hz : categoryRule ℂ C y y z ≠ 0) : z = u ∨ z = y :=
    (iff z).mp (S.mul y y z my my hz)
  exact ⟨dual,mul,((premodularData r).dim_sq_and_twist_sq_of_isUnit_det hy dual mul det).2⟩

/-- Only a rank-two factor can split off a rank-four category. For a
closed pair whose nonunit does not occur in its own square, it suffices
to rule out the two semion twists. -/
theorem RibbonStructure.isPrimeModular_of_rank_four (hm : r.IsModular ℂ)
    (hr : Nat.card (SimpleClass C) = 4)
    (test : ∀ y : SimpleClass C, y ≠ fusionUnitClass ℂ → fusionDualClass ℂ y = y →
      (∀ z, categoryRule ℂ C y y z ≠ 0 → z = fusionUnitClass ℂ ∨ z = y) →
      categoryRule ℂ C y y y = 0 ∧ twistScalar ℂ r y ^ 2 ≠ -1) : r.IsPrimeModular ℂ := by
  classical
  let := SimpleClass.fintype ℂ C
  refine ⟨hm, fun S hs => ?_⟩
  by_contra! h
  obtain ⟨e,lt,lt'⟩ := S.rank_factors hs h.1 h.2
  rw [hr] at e lt lt'
  have two : Nat.card (SimpleClass S.Category) = 2 := by
    interval_cases Nat.card (SimpleClass S.Category) <;> omega
  let K := Finset.univ.filter S.mem
  have mem (a) : a ∈ K ↔ S.mem a := by simp [K]
  have card : K.card = 2 := by
    rw [Nat.card_congr S.simpleEquiv, Nat.card_eq_fintype_card] at two
    exact (Fintype.card_subtype S.mem).symm.trans two
  let u : SimpleClass C := fusionUnitClass ℂ
  have pair : ∃ y, y ≠ u ∧ K = {u,y} := by
    obtain ⟨a,b,ne,ab⟩ := Finset.card_eq_two.mp card
    have hu := (mem u).mpr S.unit
    rw [ab, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with ha | hb
    · exact ⟨b, ha.symm ▸ ne.symm, by rw [ha, ab]⟩
    · exact ⟨a, hb.symm ▸ ne, by rw [hb, ab, Finset.pair_comm]⟩
  obtain ⟨y,hy,eq⟩ := pair
  have iff (z) : S.mem z ↔ z = u ∨ z = y := by rw [← mem, eq]; simp
  obtain ⟨dual,mul,p⟩ := S.modular_pair hs y hy iff
  obtain ⟨hz,hn⟩ := test y hy dual mul
  exact hn (p hz)

end CatLib

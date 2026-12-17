/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankThree.Moments.CenterFirstMoment
public import CatLib.FusionCategory.Center.InducedUnit

/-! # The three twist-one constituents of the induced unit

In an arbitrary rank, adjunction identifies the dimension of the endomorphism
algebra of the induced unit with the number of simple classes in the base.
In rank three its three constituents occur with multiplicity one.
-/

@[expose] public section
open CatLib.FusionCenter
noncomputable section
namespace CatLib.RankThree
open CatLib CatLib.RankTwo CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

variable [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]

/-- In rank three, the induced unit is the sum of three distinct central simples. -/
theorem inducedUnit_multiplicities (hr : Fintype.card (SimpleClass C) = 3) :
    (inducedUnitSupport (C := C)).card = 3 ∧
    ∀ b : SimpleClass (Center C), Module.finrank ℂ (b.rep ⟶ centralInductionObj ℂ (𝟙_ C)) =
      if b ∈ inducedUnitSupport then 1 else 0 := by
  classical
  let U := centralInductionObj (C := C) ℂ (𝟙_ C)
  let m (b : SimpleClass (Center C)) := Module.finrank ℂ (b.rep ⟶ U)
  have gram := hom_finrank_map_eq_sum_simples ℂ (𝟭 (Center C)) U U
  change Module.finrank ℂ (U ⟶ U) = ∑ b : SimpleClass (Center C), m b * Module.finrank ℂ (U ⟶ b.rep) at gram
  simp_rw [← simple_hom_finrank_swap ℂ _ U] at gram
  have total : ∑ b, m b * m b = 3 := gram.symm.trans ((inducedUnit_end_finrank (C := C)).trans hr)
  have bound (b : SimpleClass (Center C)) : m b ≤ 1 := by
    have h := Finset.single_le_sum (f := fun b => m b * m b) (fun i _ => Nat.zero_le _) (Finset.mem_univ b)
    rw [total] at h
    nlinarith
  have val (b : SimpleClass (Center C)) : m b = if b ∈ inducedUnitSupport then 1 else 0 := by
    by_cases h : m b = 0
    · have hb : b ∉ inducedUnitSupport := fun hb => (Finset.mem_filter.mp hb).2 h
      simp [hb, h]
    · have h1 : m b = 1 := by have := bound b; omega
      have hb : b ∈ inducedUnitSupport := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
      simp [hb, h1]
  refine ⟨?_, val⟩
  simp_rw [val] at total
  simpa [ite_mul, Finset.sum_boole] using total

/-- Label the three constituents of I(1) and identify their biproduct with
the actual induced central object. -/
theorem inducedUnit_decomposition (hr : Fintype.card (SimpleClass C) = 3) :
    ∃ b : Fin 3 ≃ ↥(inducedUnitSupport (C := C)),
      Nonempty (centralInductionObj ℂ (𝟙_ C) ≅ ⨁ fun j : Fin 3 => (b j).1.rep) := by
  obtain ⟨hs, hm⟩ := inducedUnit_multiplicities hr
  obtain ⟨n,b,⟨e⟩⟩ := inducedUnit_decomposition_of_multiplicities hm
  have hn : n = 3 := by simpa only [Fintype.card_fin, Fintype.card_coe, hs] using Fintype.card_congr b
  subst n
  exact ⟨b, ⟨e⟩⟩


end CatLib.RankThree

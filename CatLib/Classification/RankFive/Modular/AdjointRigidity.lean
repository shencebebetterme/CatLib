/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:04:32 +08:00
-/
module

public import CatLib.Classification.RankFive.Modular.AdjointSpherical
public import CatLib.Classification.RankFive.Modular.AdjointSpectrum
public import CatLib.FusionCategory.FusionChannels.TensorRecognition
public import CatLib.FusionCategory.MugerTwist
public import CatLib.FusionCategory.MugerRank
public import CatLib.Modular.MugerCriterion
public import CatLib.TensorCategory.Ribbon.UniquePivot

/-! # Rigidity of the pivotal and modular structures of the adjoint A₂ rule -/

@[expose] public section
noncomputable section
namespace CatLib.AdjointThreeFour
open CategoryTheory MonoidalCategory FusionCenter ClosedSimpleClasses
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false

section
variable {C : Type*} [Category* C] [FusionCategory ℂ C]
    {e : Fin 5 ≃ SimpleClass C} (h : categoryTable ℂ e = rule)
include h

/-- The square of the object numbered one contains every simple. -/
theorem full_square (i : SimpleClass C) : ∃ f : i.rep ⟶ (e 1).rep ⊗ (e 1).rep, f ≠ 0 := by
  obtain ⟨j,rfl⟩ := e.surjective i
  have pos : 0 < categoryTable ℂ e 1 1 j := by
    rw [h]
    exact (by decide : ∀ j, 0 < rule 1 1 j) j
  exact Module.finrank_pos_iff_exists_ne_zero.mp pos

theorem unique_pivot : Subsingleton (PivotalStructure C) :=
  subsingleton_pivotal_of_full_square ℂ (e 1) (full_square h)

theorem unique_ribbon [BraidedCategory C] : Nonempty (Unique (RibbonStructure C)) := by
  let := unique_pivot h
  let := RibbonStructure.subsingleton_of_unique_pivot C
  obtain ⟨r⟩ := ribbon h
  exact ⟨⟨⟨r⟩,fun _ => Subsingleton.elim _ _⟩⟩

/-- A change of labels preserves the pair of non-self-dual objects. -/
theorem generator {f : Fin 5 ≃ SimpleClass C} (k : categoryTable ℂ f = rule) :
    e 3 = f 3 ∨ e 3 = f 4 := by
  obtain ⟨a,ha⟩ := f.surjective (e 3)
  have z : rule a a a = 0 := by
    calc
      _ = categoryTable ℂ f a a a := by rw [k]
      _ = categoryTable ℂ e 3 3 3 := by simp only [categoryTable,ha]
      _ = 0 := by rw [h]; decide
  rcases (by decide : ∀ i, rule i i i = 0 → i = 3 ∨ i = 4) a z with rfl|rfl
  · exact .inl ha.symm
  exact .inr ha.symm

end

variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    {e : Fin 5 ≃ SimpleClass C} (h : categoryTable ℂ e = rule) (r : RibbonStructure C)
local notation "q" => twistScalar ℂ r (e 3)
local notation "T" => twistScalar ℂ r
include h

theorem twist_eq (i j : Fin 5) :
    T (e i) = T (e j) ↔ degree i = degree j := by
  rw [(phases h r).2 i,(phases h r).2 j]
  have b : ∀ a, degree a < 7 := by decide
  exact ⟨(primitive h r).pow_inj (b i) (b j),congrArg (q ^ ·)⟩

theorem isolated (i : SimpleClass C) : T i = 1 ↔ i = fusionUnitClass (C:=C) ℂ := by
  obtain ⟨i,rfl⟩ := e.surjective i
  have one : T (e 0) = 1 := ((phases h r).2 0).trans (pow_zero q)
  rw [← unit h,e.injective.eq_iff,← one,twist_eq h r]
  exact (by decide : ∀ i, degree i = degree 0 ↔ i = 0) i

/-- There is no transparent simple other than the tensor unit. -/
theorem nondegenerate : IsMugerNondegenerate C := by
  let := Fintype.ofEquiv _ e
  obtain ⟨s⟩ := ribbon h
  rw [isMugerNondegenerate_iff_centralizer_top ℂ]
  refine le_antisymm ?_ (trivial_le _)
  intro i hi
  obtain ⟨i,rfl⟩ := e.surjective i
  have sq := (⊤ : ClosedSimpleClasses ℂ C).transparent_twist_sq s (e i) trivial hi
  rw [(phases h s).2 i,← pow_mul] at sq
  have z := (primitive h s).dvd_of_pow_eq_one _ sq
  exact (congrArg e ((by decide : ∀ i, 7 ∣ degree i * 2 → i = 0) i z)).trans (unit h)

theorem prime : r.IsPrimeModular ℂ := by
  apply RibbonStructure.isPrimeModular_of_prime_rank
  · exact r.isModular_iff_isMugerNondegenerate.mpr (nondegenerate h)
  rw [Nat.card_congr e.symm,Nat.card_fin]
  decide

end CatLib.AdjointThreeFour

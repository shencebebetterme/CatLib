/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 15:59:25 +08:00
-/
module

public import CatLib.FusionCategory.Grading.TambaraYamagamiUnits
public import Mathlib.Data.Nat.Factorization.Basic

/-! # Integrality and the order of the invertible group in Tambara–Yamagami categories -/

@[expose] public section
noncomputable section
namespace CatLib.HasTambaraYamagamiRules
open CategoryTheory Limits MonoidalCategory Category BraidedCategory
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000
set_option maxRecDepth 4000

open ClosedSimpleClasses
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [BraidedFusionCategory k C] (h : HasTambaraYamagamiRules C)
local notation "U" => (Skeleton C)ˣ
set_option backward.isDefEq.respectTransparency false

include k h
theorem exceptional_sq (i : SimpleClass C) (hi : ¬ IsTensorInvertible i.rep) :
    fusionFPDim k i.rep ^ 2 = (Nat.card (U) : ℝ) := by
  let := SimpleClass.fintype k C
  have e : (fusionUniversalGrading k C).neutralClasses = leftStabilizer k i.rep :=
    SetLike.ext (fun g => h.degree_one_iff_stabilizer k hi g)
  have p : leftStabilizer k i.rep = invertibles k C := by
    have eq : (leftStabilizer k i.rep).property = (invertibles k C).property := by
      rw [← h.adjoint_eq_stabilizer k hi,h.adjoint_eq_pointed k,invertibles_property]
    exact le_antisymm ((property_le_iff ..).mp eq.le) ((property_le_iff ..).mp eq.ge)
  rw [h.fpDim_sq_eq_neutral k hi,e,p,pointed_dimension]

theorem integral_iff_square :
    IsIntegralFusion (C := C) k ↔ IsSquare (Nat.card (U)) := by
  let := SimpleClass.fintype k C
  constructor
  · intro a
    obtain ⟨i,ni⟩ : ∃ i : SimpleClass C, ¬ IsTensorInvertible i.rep := by
      by_contra! all
      exact h.nonpointed fun X _ => (all (SimpleClass.of X)).of_iso (SimpleClass.repOfIso X)
    obtain ⟨n,eq⟩ := a i.rep
    have sq := h.exceptional_sq k i ni
    rw [eq,pow_two] at sq
    exact Int.isSquare_natCast_iff.mp ⟨n,by exact_mod_cast sq.symm⟩
  rintro ⟨m,hm⟩ X
  apply (integralClasses_iff k X).mp
  intro j _
  by_cases a : IsTensorInvertible j.rep
  · exact ⟨1,by rw [fusionFPDim_rep_of_invertible k _ a,Int.cast_one]⟩
  have sq := h.exceptional_sq k j a
  rw [hm,Nat.cast_mul] at sq
  refine ⟨m,?_⟩
  rw [Int.cast_natCast]
  nlinarith [fusionFPDim_rep_pos k j,Nat.cast_nonneg (α := ℝ) m]

/-- The observation following Natale 6.5. The rank enters via the cardinality
of an elementary abelian 2-group. -/
theorem integral_iff_even_rank {r : ℕ} (card : Nat.card (U) = 2 ^ r) :
    IsIntegralFusion (C := C) k ↔ Even r := by
  rw [h.integral_iff_square k,card]
  refine ⟨?_,fun e => e.isSquare_pow 2⟩
  rintro ⟨m,hm⟩
  have a := Nat.factorization_pow_self (n := r) Nat.prime_two
  rw [hm,← sq,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,two_mul] at a
  exact ⟨_,a.symm⟩

end CatLib.HasTambaraYamagamiRules

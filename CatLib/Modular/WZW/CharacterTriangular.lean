/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:46:42 +08:00
-/
module

public import CatLib.Modular.WZW.CharacterSupport
public import CatLib.Modular.WZW.ActualCharacter

/-! # Unitriangular expansion of the actual alcove characters

Each shifted basis weight contributes a signed alternant or vanishes.
The highest basis vector contributes the diagonal entry one, and all other
labels have strictly smaller integral height.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.Weight
open QuantumGroup QuantumGroup.Lusztig CategoryTheory Module LieTheory.Affine
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {t : DynkinType} {k : ℕ} (a : Weight t k)
local notation "X" => a.alcoveModule
local notation "μ" => fun (i : a.alcoveModule.Index) => t.dynkinCoordinates.symm (a.alcoveModule.p.degree i)
local notation "f" => fun (i : a.alcoveModule.Index) => t.translatedSum 0 (((μ) i) + t.weylVector)
local notation "H" => fun (b : Weight t k) => t.height (degree b)

private theorem single_fold (i : a.alcoveModule.Index) :
    ∃ c : Weight t k → ℂ,
      c a = (if a.alcoveModule.p.degree i = a.degree then 1 else 0) ∧
      (∀ b, b ≠ a → (H) a ≤ (H) b → c b = 0) ∧
      (f) i = ∑ b, c b • t.translatedSum 0 b.shifted := by
  by_cases hi : a.alcoveModule.p.degree i = a.degree
  · refine ⟨fun b => if a = b then 1 else 0, ?_, ?_, ?_⟩
    · simp [hi]
    · exact fun b h _ => ite_eq_right (Ne.symm h)
    · simp only [hi, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true, shifted_eq]
      rfl
  rcases a.fold_lower a.alcoveVector_highest a.alcoveModule_integral i hi with he |
    ⟨b,r,hb,he⟩
  · refine ⟨0, by rw [Pi.zero_apply, ite_eq_right hi], fun _ _ _ => rfl, ?_⟩
    simp only [he, Pi.zero_apply, zero_smul, Finset.sum_const_zero]
  · refine ⟨fun z => if b = z then r else 0, ?_, ?_, ?_⟩
    · simp [hi, show b ≠ a from fun h => hb.ne (congrArg (H) h)]
    · intro z _ hz
      exact ite_eq_right (fun h : b = z => hb.not_ge (h.symm ▸ hz))
    · simp only [he, ite_smul, zero_smul, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]

/-- The formal identity in the weight lattice, before any evaluation on the torus. -/
theorem character_triangular :
    letI := a.alcoveFintype
    ∃ c : Weight t k → ℂ, c a = 1 ∧ (∀ b, b ≠ a → (H) a ≤ (H) b → c b = 0) ∧
      (∑ i, t.translatedSum ((μ) i) (vacuum t k).shifted) =
        ∑ b, c b • t.translatedSum 0 b.shifted := by
  let := a.alcoveFintype
  obtain ⟨i,hi,hu⟩ := a.top_index a.alcoveVector_highest
  choose c hc hc' he using a.single_fold
  refine ⟨fun b => ∑ j, c j b, ?_, ?_, ?_⟩
  · change (∑ j, c j a) = 1
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i), hc, ite_eq_left hi]
    exact fun j _ hj => (hc j).trans (ite_eq_right (fun h => hj (hu _ h)))
  · intro b h hb
    exact Finset.sum_eq_zero fun j _ => hc' j b h hb
  · rw [shifted_vacuum, t.character_alternant k (X) a.alcoveModule_integral]
    simp_rw [Finset.sum_smul, he]
    rw [Finset.sum_comm]

/-- The same triangular expansion in the invertible character transform. -/
theorem actualCharacter_triangular :
    ∃ c : Weight t k → ℂ, c a = 1 ∧ (∀ b, b ≠ a → (H) a ≤ (H) b → c b = 0) ∧
      a.actualCharacter = ∑ b, c b • t.characterBasis k b := by
  let := a.alcoveFintype
  obtain ⟨c,hc,hc',he⟩ := a.character_triangular
  refine ⟨c,hc,hc',?_⟩
  funext z
  apply mul_right_cancel₀ (t.normalizedS_vacuum_ne_zero k z)
  simp only [actualCharacter, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    DynkinType.characterBasis_apply, DynkinType.character_alcove, Finset.sum_mul,
    mul_assoc, div_mul_cancel₀ _ (t.normalizedS_vacuum_ne_zero k z)]
  simp_rw [← t.eval_translatedSum k _ (vacuum t k) z]
  rw [← Finset.mul_sum, ← map_sum, he, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_smul, smul_eq_mul, mul_left_comm, t.eval_translatedSum, t.phase_zero, one_mul]

end CatLib.WZW.Weight

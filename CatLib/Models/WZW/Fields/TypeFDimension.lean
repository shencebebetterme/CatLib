/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 15:45:14 +08:00
-/
module

public import CatLib.Models.WZW.Fields.TypeGDimension
public import CatLib.Modular.WZW.TypeFInduction
public import CatLib.Modular.WZW.TypeFFusion
public import CatLib.Modular.WZW.TypeFPhase

/-! # The 26-dimensional representation generates both dimension fields of F₄ -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeF
open CategoryTheory DynkinType IntermediateField Finset
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {k : ℕ} (hk : 1 ≤ k)
local notation "N" => 2*F₄.shiftedLevel k
local notation "X" => vector hk

def form : ScaledForm F₄ 2 where
  pos := by decide
  entry := ![![4,6,4,2],![6,12,8,4],![4,8,6,3],![2,4,3,2]]
  check := by decide +kernel

def heights : Fin 12 → ℕ := ![11,10,9,7,5,6,4,5,2,3,1,1]

theorem heights_eq : ∀ i : Fin 12, position 0 i = heights i := by decide +kernel

theorem vector_dimension : ((X).qdim : ℂ) = 2 +
    ∑ j, (v k ^ heights j + (v k ^ heights j)⁻¹) := by
  have p : F₄.probeValue k (X).integrableModule 0 = ((X).qdim : ℂ) :=
    (F₄.probeValue_integrable k (X) (Weight.vacuum F₄ k)).trans
      (((X).actualCharacter_eq _ (F₄.characters (X))).trans (F₄.character_qdim k (X)))
  rw [← p,vector_probe]
  simp only [y,letter_eq,heights_eq]

variable [Fintype (SimpleClass (W .F₄ k))]
local notation "F" => fusionBasedRingData (C := W F₄ k) ℂ

theorem generates : (F).globalFPField = ℚ⟮((X).qdim : ℂ)⟯ ∧
    (F).simpleFPField = (F).globalFPField := by
  let K := ℚ⟮((X).qdim : ℂ)⟯
  have hlo : K ≤ (F).globalFPField := by
    refine adjoin_simple_le_iff.mpr (square_summand ?_)
    rw [vector_verlinde_self]
    simp [vector]
  have hu : (F).simpleFPField ≤ K := by
    suffices ∀ a : Weight F₄ k, Bounds K K a from (Bounds.fields K K this).2
    refine vector_induction ?_ (by simp [Bounds])
    intro a b j e ha
    by_cases ne : b = a
    · rwa [ne]
    have m : ((X).qdim : ℂ) ∈ K := mem_adjoin_simple_self ℚ _
    apply Bounds.summand K K _ (x := X) ⟨pow_mem m 2,m⟩ ha
    rw [vector_verlinde hk _ _ ne,ite_eq_left ⟨j,e⟩]
  exact ⟨le_antisymm ((F).globalFPField_le.trans hu) hlo,
    le_antisymm (hu.trans hlo) (F).globalFPField_le⟩


end CatLib.WZW.TypeF

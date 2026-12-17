/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:35:02 +08:00
-/
module

public import CatLib.Modular.WZW.TypeE6Orbit
public import CatLib.Modular.WZW.MinusculeDual
public import CatLib.Modular.WZW.ProbeRotation

/-! # Probes, tensor support and the E₆ minuscule Pieri rule

The classical summand bound includes the first affine wall. The
Verlinde formula concerns the interior labels only.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeE6
open DynkinType CategoryTheory MonoidalCategory Finset AlternatingFourier
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
variable {k : ℕ} (hk : 1 ≤ k) (s : Bool)
local notation "V" => vector hk s

theorem vector_character : (V).HasAlcoveCharacter :=
  (V).hasAlcoveCharacter_of_minuscule (vector_minuscule hk s)

theorem vector_probe (b : Fin 6 → ℕ) :
    E₆.probeValue k (V).integrableModule b =
      ∑ j, if s then letter k b j else (letter k b j)⁻¹ := by
  rw [(vector_table hk s).probe (vector_minuscule hk s)]
  refine sum_congr rfl fun j _ => ?_
  cases s
  · change E₆.probePhase k b (E₆.dynkinCoordinates.symm (-eps j)) = (letter k b j)⁻¹
    have h : E₆.dynkinCoordinates.symm (-eps j) = -E₆.dynkinCoordinates.symm (eps j) := by
      have e := E₆.lattice_add 0 0
      rw [add_zero,left_eq_add] at e
      exact eq_neg_of_add_eq_zero_left (by rw [← lattice_add,neg_add_cancel,e])
    rw [h]
    exact map_inv (weightExponential E₆.levelForm.form (E₆.shiftedLevel k)
      (E₆.shiftWeight b)) (Multiplicative.ofAdd (E₆.dynkinCoordinates.symm (eps j)))
  · rfl

theorem vector_summand (a : Weight .E₆ k) (c : Weight .E₆ (k+1))
    (f : c.closedModule hk ⟶ a.integrableModule ⊗ (V).integrableModule) (hf : f ≠ 0) :
    ∃ j : Fin 27, c.degree = a.degree + step (s,j) :=
  (vector_table hk s).summand (vector_minuscule hk s) hk a c f hf

theorem vector_multiplicity (a : Weight .E₆ k) (c : Weight .E₆ (k+1)) :
    Module.finrank ℂ (c.closedModule hk ⟶ a.integrableModule ⊗ (V).integrableModule) ≤ 1 :=
  Weight.minuscule_multiplicity hk a (V) (vector_minuscule hk s) c

theorem vector_shift_iff (a c : Weight .E₆ k) :
    c.shifted - a.shifted ∈ Set.range (V).translate ↔
      ∃ j : Fin 27, c.degree = a.degree + step (s,j) := (vector_table hk s).shift_iff a c

theorem vector_verlinde (a c : Weight .E₆ k) :
    E₆.verlinde k (V) a c = if ∃ j : Fin 27, c.degree = a.degree + step (s,j) then 1 else 0 := by
  rw [(vector_table hk s).verlinde (vector_minuscule hk s) a c]
  split_ifs <;> rfl

theorem vector_dual :
    Nonempty ((V).integrableModuleᘁ ≅ (vector hk (!s)).integrableModule) := by
  refine Weight.minuscule_dual _ _ (vector_minuscule hk s)
    ⟨_,vector_mem hk s (topIndex (!s))⟩ ?_
  rw [Equiv.apply_symm_apply,vector_degree hk,neg_step,neg_neg]

theorem reverse_vector (a c : Weight .E₆ k)
    (hr : Nonempty (Retract c.integrableModule (a.integrableModule ⊗ (V).integrableModule))) :
    ∃ f : a.integrableModule ⟶ c.integrableModule ⊗ (vector hk (!s)).integrableModule, f ≠ 0 :=
  Weight.reverse_retract a c _ _ (vector_dual hk s) hr

end CatLib.WZW.TypeE6

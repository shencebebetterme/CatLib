/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:25:49 +08:00
-/
module

public import CatLib.Modular.WZW.TypeE7Orbit
public import CatLib.Modular.WZW.MinusculeDual
public import CatLib.Modular.WZW.ProbeRotation

/-! # Probes, tensor support and the E₇ minuscule Pieri rule

The classical summand bound includes the first affine wall. The
Verlinde formula concerns the interior labels only.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeE7
open DynkinType CategoryTheory MonoidalCategory Finset AlternatingFourier
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
variable {k : ℕ} (hk : 1 ≤ k)
local notation "J" => Bool × Fin 28
local notation "V" => vector hk

theorem vector_character : (V).HasAlcoveCharacter :=
  (V).hasAlcoveCharacter_of_minuscule (vector_minuscule hk)

theorem vector_probe (b : Fin 7 → ℕ) :
    E₇.probeValue k (V).integrableModule b = ∑ j, y k b j := by
  rw [(vector_table hk).probe (vector_minuscule hk), Fintype.sum_prod_type,
    Fintype.sum_bool, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => congrArg (letter k b j + ·) ?_
  change E₇.probePhase k b (E₇.dynkinCoordinates.symm (-eps j)) = _
  have h : E₇.dynkinCoordinates.symm (-eps j) = -E₇.dynkinCoordinates.symm (eps j) := by
    have e := E₇.lattice_add 0 0
    rw [add_zero,left_eq_add] at e
    exact eq_neg_of_add_eq_zero_left (by rw [← lattice_add,neg_add_cancel,e])
  rw [h]
  exact map_inv (weightExponential E₇.levelForm.form (E₇.shiftedLevel k)
    (E₇.shiftWeight b)) (Multiplicative.ofAdd (E₇.dynkinCoordinates.symm (eps j)))

theorem vector_summand (a : Weight .E₇ k) (c : Weight .E₇ (k+1))
    (f : c.closedModule hk ⟶ a.integrableModule ⊗ (V).integrableModule) (hf : f ≠ 0) :
    ∃ j : J, c.degree = a.degree + step j :=
  (vector_table hk).summand (vector_minuscule hk) hk a c f hf

theorem vector_multiplicity (a : Weight .E₇ k) (c : Weight .E₇ (k+1)) :
    Module.finrank ℂ (c.closedModule hk ⟶ a.integrableModule ⊗ (V).integrableModule) ≤ 1 :=
  Weight.minuscule_multiplicity hk a (V) (vector_minuscule hk) c

theorem vector_shift_iff (a c : Weight .E₇ k) :
    c.shifted - a.shifted ∈ Set.range (V).translate ↔
      ∃ j : J, c.degree = a.degree + step j := (vector_table hk).shift_iff a c

theorem vector_verlinde (a c : Weight .E₇ k) :
    E₇.verlinde k (V) a c = if ∃ j : J, c.degree = a.degree + step j then 1 else 0 := by
  rw [(vector_table hk).verlinde (vector_minuscule hk) a c]
  split_ifs <;> rfl

theorem vector_self_dual : Nonempty ((V).integrableModuleᘁ ≅ (V).integrableModule) := by
  refine Weight.minuscule_dual _ _ (vector_minuscule hk)
    ⟨_,vector_mem hk (false,0)⟩ ?_
  rw [Equiv.apply_symm_apply,vector_degree hk]
  rfl

theorem reverse_vector (a c : Weight .E₇ k)
    (hr : Nonempty (Retract c.integrableModule (a.integrableModule ⊗ (V).integrableModule))) :
    ∃ f : a.integrableModule ⟶ c.integrableModule ⊗ (V).integrableModule, f ≠ 0 :=
  Weight.reverse_retract a c _ _ (vector_self_dual hk) hr

end CatLib.WZW.TypeE7

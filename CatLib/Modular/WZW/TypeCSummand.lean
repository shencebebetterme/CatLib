/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:18:42 +08:00
-/
module

public import CatLib.Modular.WZW.TypeCOrbit
public import CatLib.Modular.WZW.MinusculeFusion
public import CatLib.Modular.WZW.MinusculeMultiplicity

/-! # The vector step and the Verlinde support in type C

A highest summand adds one letter, including at the first affine wall.
For interior labels the same letter condition computes the numerical
Verlinde coefficient.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeC
open CategoryTheory MonoidalCategory DynkinType
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k)
local notation "T" => C n hn
local notation "J" => Bool × Fin n
local notation "V" => exterior hn hk 1

theorem vector_summand (a : Weight (T) k) (c : Weight (T) (k+1))
    (f : c.closedModule hk ⟶ a.integrableModule ⊗ (V).integrableModule) (hf : f ≠ 0) :
    ∃ j : J, c.degree = a.degree + step j := by
  obtain ⟨ν,e⟩ := Weight.minuscule_summand hk a (V) (vector_minuscule hn hk) c f hf
  obtain ⟨j,hj⟩ := vector_orbit hn hk ν
  exact ⟨j,hj ▸ e⟩

theorem vector_multiplicity (a : Weight (T) k) (c : Weight (T) (k+1)) :
    Module.finrank ℂ (c.closedModule hk ⟶ a.integrableModule ⊗ (V).integrableModule) ≤ 1 :=
  Weight.minuscule_multiplicity hk a (V) (vector_minuscule hn hk) c

theorem vector_shift_iff (a c : Weight (T) k) :
    c.shifted - a.shifted ∈ Set.range (V).translate ↔
      ∃ j : J, c.degree = a.degree + step j := by
  rw [Weight.shifted_eq, Weight.shifted_eq, add_sub_add_right_eq_sub]
  have he (j : J) : (T).dynkinCoordinates (c.vector - a.vector) = step j ↔
      c.degree = a.degree + step j := by
    rw [← Equiv.eq_symm_apply, sub_eq_iff_eq_add', ← (T).dynkinCoordinates.symm.injective.eq_iff
      (a := c.degree) (b := a.degree + step j), (T).lattice_add]
    rfl
  constructor
  · intro h
    obtain ⟨j,hj⟩ := vector_orbit hn hk ⟨_,h⟩
    exact ⟨j,(he j).mp hj⟩
  · rintro ⟨j,hj⟩
    have eq := (T).dynkinCoordinates.eq_symm_apply.mpr ((he j).mpr hj)
    rw [eq]
    exact vector_mem hn hk j

theorem vector_verlinde (a c : Weight (T) k) :
    (T).verlinde k (V) a c = if ∃ j : J, c.degree = a.degree + step j then 1 else 0 := by
  rw [(V).verlinde_minuscule (vector_minuscule hn hk)]
  simp only [vector_shift_iff hn hk a c]

end CatLib.WZW.TypeC

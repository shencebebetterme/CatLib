/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 18:43:00 +08:00
-/
module

public import CatLib.Models.WZW.Metaplectic.Table
public import CatLib.Models.WZW.Metaplectic.TypeBSpectrum
public import CatLib.Models.WZW.Fields.TypeBLevels

/-! # Naidu–Rowell for the quantum category of type B at level two -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeB.LevelTwo
open CategoryTheory DynkinType Corner CatLib.WZW.Metaplectic Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 2000000
variable {n : ℕ} (hn : 2 ≤ n)
local notation "T" => B n hn
local notation "L" => Weight (T) 2
local notation "O" => Weight.vacuum (T) 2
local notation "V" => vector hn (k := 2) (by decide)
local notation "R" => vector hn (k := 1) le_rfl
local notation "J" => along (R) 2
local notation "G" => exterior hn (k := 2) le_rfl
local notation "m₀" => (n)
local notation "N" => (2*n+1)
local notation "i₀" => (⟨0,by omega⟩ : Fin n)
local notation "i₁" => (⟨1,by omega⟩ : Fin n)
local notation "χ" => characterBasis (T) 2
open ArtinBraid

theorem integral_iff : IsIntegralFusion (C := W (T) 2) ℂ ↔ IsSquare (N) := by
  let := SimpleClass.fintype ℂ (W (T) 2)
  refine ⟨integral_square _ (spin hn (k := 2) (by decide)) (by simpa using spin_two hn),fun h => Metaplectic.integral ?_⟩
  rw [(level_two hn).2]
  simpa using field_square h

theorem upper (i j : Fin 2) : link (points hn i) (points hn j) = 1 := by
  have f : value (R) (points hn j) = 1 := by
    fin_cases j
    · exact at_vacuum _
    · change value (R) (J) = _
      rw [left_phase hn (vector_integral hn),phase_self,one_pow]
  fin_cases i
  · change link (O) _ = _
    rw [Metaplectic.unit,points_dim,Complex.ofReal_one]
  change link (J) _ = _
  rw [corner (vector_integral hn),f,points_dim,Complex.ofReal_one,one_mul]

theorem mixed (i : Fin 2) (j : ℕ) (l : 1 ≤ j) (u : j ≤ n) :
    link (points hn i) ((G) j) = 2 := by
  fin_cases i
  · change link (O) _ = _
    rw [Metaplectic.unit,gamma_dim hn j l u]; norm_num
  change link (J) _ = _
  rw [corner (vector_integral hn),gamma_phase hn (vector_integral hn) j l u,
    phase_self,one_pow,one_mul,gamma_dim hn j l u]
  norm_num

variable {t : ℕ}

def table (h : 2*n+1 = t^2) :
    CatLib.Metaplectic.Table (W (T) 2) (t^2) 2 (t/2) t := by
  have p : 0 < t := Nat.pos_of_ne_zero (fun e => by simp [e] at h)
  have lim : t * (t/2) ≤ n := by
    have := Nat.mul_le_mul_left t (Nat.div_mul_le_self t 2)
    nlinarith
  refine (spectrum hn).table (Function.Embedding.refl _) p lim ?_
    (upper hn) (fun i j l u _ => mixed hn i j l u) ?_
  · rw [global_dim,h]
  rw [← h]
  exact cosine_block hn

/-- Theorem 3.3. -/
theorem square (h : 2*n+1 = t^2) :
    IsGroupTheoreticalFusion ℂ (W (T) 2) ∧ PropertyF (W (T) 2) := by
  have odd : Odd t := by
    have : Odd (t^2) := ⟨n,h.symm⟩
    exact (Nat.odd_pow_iff (by decide : 2 ≠ 0)).mp this
  exact CatLib.Metaplectic.typeB odd ((integral_iff hn).mpr ⟨t,by rw [h,sq]⟩) (table hn h)

theorem propertyF (int : IsIntegralFusion (C := W (T) 2) ℂ) :
    PropertyF (W (T) 2) := by
  obtain ⟨t,e⟩ := (integral_iff hn).mp int
  exact (square hn (t := t) (by rw [sq,e])).2

end CatLib.WZW.TypeB.LevelTwo

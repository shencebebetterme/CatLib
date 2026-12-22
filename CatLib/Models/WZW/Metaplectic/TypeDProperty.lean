/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 18:43:25 +08:00
-/
module

public import CatLib.Models.WZW.Metaplectic.Table
public import CatLib.Models.WZW.Metaplectic.TypeDSpectrum
public import CatLib.Models.WZW.Fields.TypeDLevels

/-! # Naidu–Rowell for the quantum category of type D at level two -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeD.LevelTwo
open CategoryTheory DynkinType Corner CatLib.WZW.Metaplectic Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 2000000
variable {n : ℕ} (hn : 4 ≤ n)
local notation "T" => D n hn
local notation "L" => Weight (T) 2
local notation "O" => Weight.vacuum (T) 2
local notation "V" => vector hn (k := 2) (by decide)
local notation "R" => vector hn (k := 1) le_rfl
local notation "J" => along (R) 2
local notation "G" => exterior hn (k := 2) le_rfl
local notation "m₀" => (n-1)
local notation "N" => (2*n)
local notation "i₀" => (⟨0,by omega⟩ : Fin n)
local notation "i₁" => (⟨1,by omega⟩ : Fin n)
local notation "χ" => characterBasis (T) 2
local notation "U" => fun r => along (spin hn (k := 1) le_rfl r) 2
open ArtinBraid

theorem integral_iff : IsIntegralFusion (C := W (T) 2) ℂ ↔ IsSquare n := by
  let := SimpleClass.fintype ℂ (W (T) 2)
  refine ⟨integral_square _ _ (spin_two hn true),fun h => Metaplectic.integral ?_⟩
  rw [(level_two hn).2]
  exact field_square h

variable {x : ℕ}

def count (x : ℕ) := if x % 2 = 0 then 4 else 2

def index (x : ℕ) : Fin (count x) ↪ Fin 4 :=
  ⟨Fin.castLE (by unfold count; split <;> decide),fun _ _ e => Fin.ext (congrArg (@Fin.val 4) e)⟩

theorem selected (h : n = x^2) (i : Fin (count x)) :
    points hn (index x i) = O ∨ points hn (index x i) = J ∨
      ∃ r, points hn (index x i) = (U) r ∧ Even n := by
  have b : (index x i).val < count x := i.isLt
  generalize index x i = j at *
  have e (m : 2 ≤ j.val) : Even n := by
    unfold count at b
    split at b
    · rw [h,sq]
      exact (Nat.even_iff.mpr ‹x % 2 = 0›).mul_right _
    omega
  fin_cases j
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr ⟨true,rfl,e (by decide)⟩)
  exact Or.inr (Or.inr ⟨false,rfl,e (by decide)⟩)

theorem phase (h : n = x^2) {a : Weight (T) 1} (p : Integral a)
    (s : value a (V) = 1 ∨ value a (V) = -1) (j : Fin (count x)) :
    value a (points hn (index x j)) = 1 := by
  rcases selected hn h j with e|e|⟨r,e,f⟩
  · rw [e,at_vacuum]
  · rw [e,left_phase hn p]
    rcases s with g|g <;> rw [g] <;> norm_num
  rw [e,right_phase hn p]
  rcases s with g|g
  · rw [g,one_pow]
  rw [g,f.neg_one_pow]

theorem upper (h : n = x^2) (i j : Fin (count x)) :
    link (points hn (index x i)) (points hn (index x j)) = 1 := by
  rcases selected hn h i with e|e|⟨r,e,_⟩
  · rw [e,Metaplectic.unit,points_dim,Complex.ofReal_one]
  · rw [e,Metaplectic.corner (vector_integral hn),phase hn h (vector_integral hn) (Or.inl (phase_self hn _)),
      points_dim,Complex.ofReal_one,one_mul]
  rw [e,Metaplectic.corner (spin_integral hn r),phase hn h (spin_integral hn r) (Or.inr (spin_sign hn r)),
    points_dim,Complex.ofReal_one,one_mul]

theorem mixed (h : n = x^2) (i : Fin (count x)) (j : ℕ) (l : 1 ≤ j) (u : j ≤ n-1)
    (d : 2*x ∣ j) : link (points hn (index x i)) ((G) j) = 2 := by
  have f : Even j := even_iff_two_dvd.mpr (dvd_trans (dvd_mul_right _ _) d)
  rcases selected hn h i with e|e|⟨r,e,_⟩
  · rw [e,Metaplectic.unit,gamma_dim hn j l u]; norm_num
  · rw [e,Metaplectic.corner (vector_integral hn),gamma_phase hn (vector_integral hn) j l u,
      phase_self,one_pow,one_mul,gamma_dim hn j l u]
    norm_num
  rw [e,Metaplectic.corner (spin_integral hn r),gamma_phase hn (spin_integral hn r) j l u,
    spin_sign,f.neg_one_pow,one_mul,gamma_dim hn j l u]
  norm_num

def table (h : n = x^2) :
    CatLib.Metaplectic.Table (W (T) 2) (2*x^2) (count x) ((x-1)/2) (2*x) := by
  have pos : 0 < x := Nat.pos_of_ne_zero (fun e => by simp [e] at h; omega)
  have lim : 2*x*((x-1)/2) ≤ n-1 := by
    have r : (x-1)/2*2 + 1 ≤ x := by omega
    have : 2*x*((x-1)/2) < n := by nlinarith [Nat.mul_le_mul_left x r]
    omega
  refine (spectrum hn).table (index x) (by omega) lim ?_ (upper hn h) (mixed hn h) ?_
  · rw [global_dim,← h]
  rw [← h]
  exact cosine_block hn

/-- Theorem 3.5. -/
theorem square (h : n = x^2) :
    IsGroupTheoreticalFusion ℂ (W (T) 2) ∧ PropertyF (W (T) 2) := by
  have pos : 0 < x := Nat.pos_of_ne_zero (fun e => by simp [e] at h; omega)
  exact CatLib.Metaplectic.typeD pos ((integral_iff hn).mpr ⟨x,by rw [h,sq]⟩) (table hn h)

theorem propertyF (int : IsIntegralFusion (C := W (T) 2) ℂ) :
    PropertyF (W (T) 2) := by
  obtain ⟨x,e⟩ := (integral_iff hn).mp int
  exact (square hn (x := x) (by rw [sq,e])).2

end CatLib.WZW.TypeD.LevelTwo

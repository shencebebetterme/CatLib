/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:59:32 +08:00
-/
import CatLib.Modular.WZW.TypeBFusion

/-! # The odd orthogonal vector fusion rule including the short-root correction -/

open CatLib CatLib.WZW CatLib.WZW.TypeB
open scoped Classical
noncomputable section
variable {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k)
local notation "T" => DynkinType.B n hn
local notation "V" => vector hn hk

example : (V).HasAlcoveCharacter := vector_character hn hk

example (a c : Weight (T) k) (hne : c ≠ a) :
    (T).verlinde k (V) a c = if ∃ j, c.degree = a.degree + step j then 1 else 0 :=
  vector_verlinde hn hk a c hne

example : (T).verlinde k (V) (spin hn hk) (spin hn hk) = 1 := by
  rw [vector_verlinde_self]
  simp [spin]

example : (T).verlinde k (V) (V) (V) = 0 := by
  rw [vector_verlinde_self]
  simp [vector,spinNode,Fin.ext_iff,show n-1 ≠ 0 by omega]

#print axioms Weight.actualCharacter_mul_basis
#print axioms vector_character
#print axioms vector_verlinde_all

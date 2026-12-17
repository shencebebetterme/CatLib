/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:10:22 +08:00
-/
import CatLib.Modular.WZW.TypeAPhase
import CatLib.Modular.WZW.TypeARotation

open CategoryTheory CatLib.WZW CatLib.WZW.TypeA CatLib.WZW.DynkinType
open CatLib.QuantumGroup.Lusztig

variable {n k : ℕ} (hn : 1 ≤ n)
local notation "T" => A n hn

example (a : Weight (T) k) (i j : Fin (n+1)) (h : i ≠ j) :
    letter hn k a.val i ≠ letter hn k a.val j :=
  fun e => h (letter_injective hn k a e)

example (a b : Fin n → ℕ) (i j : Fin (n+1)) (hij : i ≠ j)
    (h : (fun l => (b l : ℤ)) = (fun l => (a l : ℤ)) + eps j) :
    letter hn k b i = u hn k * letter hn k a i := by
  rw [letter_shift hn k a b j h i, ite_eq_right hij, mul_one]

example (X : (T).TypeOneModules k) [Simple X] (a : Fin n → ℕ)
    {x : X.obj.obj.V} (hx : GradedHighest a X.obj x) :
    (T).probeValue k X (Pi.single ⟨0,hn⟩ k) = (T).centralPhase
      ((T).dynkinCoordinates.symm (Pi.single ⟨0,hn⟩ 1)) (fun i => (a i : ℤ)) *
        (T).probeValue k X 0 :=
  probeValue_rotation_A hn k X a hx

#print axioms probeValue_rotation_A
#print axioms letter_shift
#print axioms letter_injective

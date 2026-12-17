/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 22:20:25 +08:00
-/
import CatLib.Modular.WZW.TypeE8CriticalData
import CatLib.Modular.WZW.TypeE8ForkData
import CatLib.Modular.WZW.TypeE8FiveTests

open CatLib.WZW CatLib.WZW.TypeE8 CatLib.WZW.DynkinType

example (k : ℕ) (hk : 4 ≤ k) : Critical.data.Regular (v k) :=
  Critical.regular (by rw [shiftedLevel,dualCoxeter_E₈]; omega) (v_primitive k)

example (k : ℕ) (hk : 5 ≤ k) : Fork.data.Regular (v k) :=
  Fork.regular (by rw [shiftedLevel,dualCoxeter_E₈]; omega) (v_primitive k)

example {k : ℕ} (a b : Weight E₈ k) (ha : a.val = Critical.data.target 3)
    (hb : b.val = Critical.data.target 4) :
    (a.qdim : ℂ) * (v k ^ 7 * CatLib.CyclotomicCheck.factors (v k) [7,19,26]) =
      (b.qdim : ℂ) * CatLib.CyclotomicCheck.factors (v k) [15,21,30] :=
  Critical.data.ratio Critical.valid a b ha hb

#print axioms Critical.valid
#print axioms Critical.regular
#print axioms Fork.valid
#print axioms Fork.regular
#print axioms Five.solve

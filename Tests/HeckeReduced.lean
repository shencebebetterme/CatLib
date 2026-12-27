/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:32:00 +08:00
-/
import CatLib.BraidGroup.Hecke.Wenzl.SimpleModules

open CatLib CatLib.HeckeAlgebra CatLib.HeckeAlgebra.Wenzl

variable {k K n m : ℕ} [NeZero (k + K)] (hl : 3 ≤ k + K) (hk : 2 ≤ k) (hK : 0 < K)

include hk hK in
example : IsSemisimpleRing (radical hl k n).ringCon.Quotient :=
  isSemisimpleRing_quotient hl hk hK n

example (hmn : m ≤ n) (a : Reduced k K m) :
    reducedTrace hl hk hK n (star (reducedIncl hl hk hK hmn a)) =
      star (reducedTrace hl hk hK m a) := by
  rw [← map_star, reducedTrace_reducedIncl]
  exact (reducedTrace_faithful hl hk hK m).2.2.1 a

example (μ : Alc k (k+K) n) : IsSimpleModule (Reduced k K n) (Simple hl hk hK μ) :=
  simple_isSimpleModule hl hk hK μ

example (V : Type) [AddCommGroup V] [Module (Reduced k K n) V]
    [IsSimpleModule (Reduced k K n) V] :
    ∃! μ : Alc k (k+K) n, Nonempty (Simple hl hk hK μ ≃ₗ[Reduced k K n] V) :=
  existsUnique_simple hl hk hK V

#print axioms CatLib.HeckeAlgebra.Wenzl.reducedTrace_faithful
#print axioms CatLib.HeckeAlgebra.Wenzl.existsUnique_simple
#print axioms CatLib.HeckeAlgebra.Wenzl.exists_restriction

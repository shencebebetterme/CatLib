/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 12:33:03 +08:00
-/
module

public import CatLib.Modular.Transitive.EvenPerron

/-! # Normalized even SU(2) rows and the weight-two test -/

@[expose] public section
noncomputable section
namespace CatLib.Transitive
open CategoryTheory MonoidalCategory FusionCenter SlTwo
open scoped Classical
set_option maxHeartbeats 900000
variable {k : ℕ} {q : ℂ}
local notation "Iₖ" => Fin (k / 2 + 1)
set_option backward.isDefEq.respectTransparency false
namespace EvenRows

theorem normalized (prim : IsPrimitiveRoot (q^2) (k+2)) (i j : Iₖ) :
    bracket q ((2*i.val+1)*(2*j.val+1)) / bracket q (2*i.val+1) =
      bracket (q^(2*i.val+1)) (2*j.val+1) := by
  have nq : q ≠ 0 := fun z => prim.ne_zero (by omega) (by rw [z];simp)
  have nz : q - q⁻¹ ≠ 0 := by
    intro e
    apply prim.ne_one (by omega)
    rw [sq]
    exact (congrArg (q * ·) (sub_eq_zero.mp e)).trans (mul_inv_cancel₀ nq)
  rw [bracket,bracket,bracket,pow_mul,div_div_div_cancel_right₀ nz]

theorem test (prim : IsPrimitiveRoot (q^2) (k+2)) {n : ℕ} (pos : 0 < n) (lt : n < k+2)
    (σ : ℂ ≃ₐ[ℚ] ℂ) (eq : σ (bracket q 3) = bracket (q^n) 3) : n.Coprime (k+2) := by
  have a := row_three prim (n := 1) (by omega) (by omega)
  simp only [pow_one] at a
  rw [a,row_three prim pos lt,map_add,map_add,map_one,map_inv₀] at eq
  have p := prim.map_of_injective σ.injective
  apply (prim.pow_iff_coprime (by omega) n).mp
  rcases (trace_iff (p.ne_zero (by omega)) (pow_ne_zero n (prim.ne_zero (by omega)))).mp eq with e|e
  · rwa [← e]
  rw [e] at p
  simpa using p.inv

end EvenRows
end CatLib.Transitive

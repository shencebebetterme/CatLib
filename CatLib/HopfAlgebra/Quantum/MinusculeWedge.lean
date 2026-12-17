/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:02:26 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.MinusculeWord
public import CatLib.HopfAlgebra.Quantum.WeightWedge

/-! # Quantum alternating tensors in minuscule modules

Alternate a list of distinct letters with coefficients
`(-q⁻¹)^(inversions σ)`. For a paired node the two possible orders
of the active letters cancel. The proof works directly with vectors
and never divides by a quantum factorial.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.MinusculeOrbit
open Lusztig
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {k ι Ω : Type} [Field k] [CharZero k] [Fintype Ω] [DecidableEq Ω]
  (D : Datum k ι) (o : MinusculeOrbit D.A Ω) {m : ℕ} (v : Fin m → Ω)

local notation "T" => o.tensorPower D m

/-- The unnormalized quantum alternating tensor. -/
abbrev wedge : (T).obj.V := (o.letterModule D).wedge v

theorem wedge_ne_zero (hv : Function.Injective v) : o.wedge D v ≠ 0 :=
  (o.letterModule D).wedge_ne_zero v hv

theorem wedge_weight :
    HasWeight D (T).obj (∑ j, o.label (v j)) (o.wedge D v) :=
  (o.letterModule D).wedge_weight v

theorem wedge_proj :
    (T).p.proj (∑ j, o.label (v j)) (o.wedge D v) = o.wedge D v :=
  (o.letterModule D).wedge_proj v

omit [CharZero k] in
theorem shortLetters (i : ι) : (o.letterModule D).ShortLetters v i :=
  fun s j => o.dp_letter_zero D s i (v j)

/-- Bounds on the number of active letters imply all higher vanishing relations. -/
theorem wedge_killed (s : Half) (i : ι) (n : ℕ)
    (h : (∑ j, if o.label (v j) i = source s then 1 else 0) < n) :
    (T).obj.ρ (dp D s i n) (o.wedge D v) = 0 :=
  (o.letterModule D).wedge_killed v s i (o.shortLetters D v i) n h

/-- A pair of consecutive letters joined by a simple arrow is invariant
for the corresponding rank-one quantum group. -/
theorem wedge_pair (i : ι) (hi : D.param i = D.q) (a b : Fin m) (hab : a.val + 1 = b.val)
    (ha : o.label (v a) i = 1) (hb : o.label (v b) i = -1)
    (hr : o.reflect i (v a) = v b)
    (hz : ∀ j, j ≠ a → j ≠ b → o.label (v j) i = 0) (s : Half) :
    (T).obj.ρ (dp D s i 1) (o.wedge D v) = 0 := by
  refine (o.letterModule D).wedge_pair v i hi a b hab ha hb (o.shortLetters D v i) ?_ ?_ hz s
  · change (o.representation D).ρ _ (o.basis D _) = o.basis D _
    rw [dp_one_basis, source, ite_eq_left ha, hr]
  · change (o.representation D).ρ _ (o.basis D _) = o.basis D _
    rw [dp_one_basis, source, ite_eq_left hb, ← hr, o.reflect_twice D]

end CatLib.QuantumGroup.MinusculeOrbit

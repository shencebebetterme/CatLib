/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Palcoux.FifthOrder

/-! # Frequencies at each fifth root of unity -/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.Palcoux.Modal
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {L : Type*} [Fintype L] (d : Modal L) (z : ℂ) (prim : IsPrimitiveRoot z 60)

def freq (k : Kind) (j : Fin 5) :=
  ((d.fiber k).filter fun i => d.t i = z ^ (12*j.val)).card

include prim

theorem freq_sum {k : Kind} (h : Middle k) (f : ℂ → ℂ) :
    ∑ i ∈ d.fiber k, f (d.t i) =
      ∑ j : Fin 5, (d.freq z k j : ℂ) * f (z ^ (12*j.val)) := by
  have root : IsPrimitiveRoot (z^12) 5 := prim.pow (by decide) rfl
  have unique (i : L) (hi : i ∈ d.fiber k) :
      ∃ a : Fin 5, ∀ j : Fin 5, d.t i = z ^ (12*j.val) ↔ j = a := by
    obtain ⟨a,lt,eq⟩ := root.eq_pow_of_pow_eq_one (d.fifth (by rwa [(d.fiber_iff _ _).mp hi]))
    exact ⟨⟨a,lt⟩,fun j => by
      rw [pow_mul]
      exact ⟨fun v => Fin.ext (root.pow_inj j.isLt lt (v.symm.trans eq.symm)),fun v => by
        rw [v]; exact eq.symm⟩⟩
  have slice (j : Fin 5) :
      (d.freq z k j : ℂ) * f (z ^ (12*j.val)) =
        ∑ i ∈ d.fiber k, if d.t i = z ^ (12*j.val) then f (d.t i) else 0 := by
    rw [← Finset.sum_filter]
    refine Eq.trans ?_ (Finset.sum_congr rfl fun i hi =>
      congrArg f (Finset.mem_filter.mp hi).2.symm)
    simp [freq]
  simp_rw [slice]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨a,e⟩ := unique i hi
  simp [e]

theorem freq_count {k : Kind} (h : Middle k) : ∑ j, d.freq z k j = d.count k := by
  have eq := d.freq_sum z prim h (fun _ => 1)
  simp at eq
  exact_mod_cast eq.symm

end CatLib.MoritaClassification.Palcoux.Modal

/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:13:02 +08:00
-/
import CatLib.Models.IzumiXu.Galois.Orbit

/-! # Tensor classes in the two Galois families on C₃ -/

open CatLib CatLib.TensorCategory CatLib.IzumiXu
open CatLib.IzumiXu.Galois

example : Nat.card (Quotient (orbitRel .three)) = 4 := orbit_card _

example : Nat.card (Quotient (orbitRel .six)) = 4 := orbit_card _

example (s : Branch) : Nonempty (Bool × Bool ↪ Quotient (tensorRel s)) := ⟨four s⟩

example (s : Branch) (σ τ : ℂ ≃+* ℂ) :
    IsTensorEquivalent ℂ (Space s σ) (Space s τ) ↔ parameter s σ = parameter s τ :=
  Galois.tensor_iff

example (s : Branch) (σ : ℂ ≃+* ℂ) :
    ∃! b : Bool × Bool, IsTensorEquivalent ℂ (Space s σ) (Space s (automorphism s b)) :=
  normal_form s σ

example (s : Branch) (σ : ℂ ≃+* ℂ) :
    (row s).Represents (Space s σ) := ⟨(Galois.realization s σ).identification⟩

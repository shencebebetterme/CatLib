/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 16:16:22 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Kelly.Triangle.Relations
public import CatLib.CategoryTheory.Abelian.Kelly.Finite.Row
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic


/-! # An integrality obstruction to coherence of a tensor square
-/

@[expose] public section
noncomputable section
namespace CatLib.Kelly.Triangle
open CategoryTheory Category Limits Opposite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

universe u v w
open Sketch

open ZeroObject
attribute [local instance] Abelian.hasFiniteBiproducts

open CatLib.Kelly.Finite

open scoped TensorProduct

namespace Square
variable (k R : Type u) [CommRing k] [CommRing R] [Algebra k R]

variable (x : R)

abbrev relation := Row.map k (diff k R x) (first k R) (second k R)

/-- If the single kernel in question is finitely generated, all powers of x
are contained in a finite module over k. -/
theorem powers (h : FG (kernel (relation k R x))) :
    ∃ M : Submodule k R, M.FG ∧ ∀ n : ℕ, x^n ∈ M := by
  obtain ⟨U,g,w⟩ := Row.bounded k (diff k R x) (first k R) (second k R)
    (P k R) (by
      rintro ⟨(_|_),(_|_)⟩
      · exact .inl (end_finite k R)
      · exact .inr (at_Q k R x)
      · exact .inr (fun _ b _ _ => from_W k R b)
      · exact .inr (fun _ b _ _ => from_D k R b)) h
  let e : (P k R ⟶ Q k R) →ₗ[k] R := (TensorProduct.lid k R).toLinearMap
  refine ⟨_,g.map e,fun n => ?_⟩
  obtain ⟨a,ha⟩ := at_P k R x n
  exact ⟨_,w a _ _ ha,one_smul k (x^n)⟩

/-- Coherence at this row implies integrality over a Noetherian base. -/
theorem integral [IsNoetherianRing k] (h : FG (kernel (relation k R x))) :
    IsIntegral k x := by
  obtain ⟨M,g,w⟩ := powers k R x h
  refine IsIntegral.of_mem_of_fg (Algebra.adjoin k {x}) (g.of_le ?_) x (Algebra.subset_adjoin rfl)
  rw [Algebra.adjoin_eq_span,← Submonoid.powers_eq_closure,Submodule.span_le]
  rintro _ ⟨n,rfl⟩
  exact w n

theorem noncoherent [IsNoetherianRing k] (h : ¬ IsIntegral k x) :
    ¬ Coherent k (L k R) :=
  fun coh => h (integral k R x (Row.generated k (diff k R x) _ _ coh))

end Square

end CatLib.Kelly.Triangle

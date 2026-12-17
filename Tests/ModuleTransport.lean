/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 12:25:12 +08:00
-/
import CatLib.CategoryTheory.Homological.ModuleTransport

/-! # Clients for lifting cochains into a larger module universe -/

noncomputable section
open CategoryTheory CatLib
universe u v w

variable {k : Type w} [CommRing k] {U : ℕ → ModuleCat.{v} k} {V : ℕ → ModuleCat.{max v u} k}
    (d : ∀ n, U n ⟶ U (n + 1)) (sq : ∀ n, d n ≫ d (n + 1) = 0)
    (e : ∀ n, U n ≃ₗ[k] V n)

example (n : ℕ) (x : V n) :
    ModuleTransport.differential d e n x = e (n + 1) (d n ((e n).symm x)) :=
  ModuleTransport.differential_apply d e n x

example :
    ((ModuleCat.uliftFunctor.{u,v} k).mapHomologicalComplex _).obj (CochainComplex.of U d sq) ≅
    ModuleTransport.complex d sq e :=
  ModuleTransport.iso d sq e

example (n : ℕ) :
    (CochainComplex.of U d sq).homology n ≃ₗ[k] (ModuleTransport.complex d sq e).homology n :=
  ModuleTransport.homologyEquiv d sq e n

#print axioms CochainTransport.mapOfIso
#print axioms ModuleTransport.differential_apply
#print axioms ModuleTransport.differential_sq
#print axioms ModuleTransport.iso
#print axioms ModuleTransport.liftHomologyEquiv
#print axioms ModuleTransport.homologyEquiv

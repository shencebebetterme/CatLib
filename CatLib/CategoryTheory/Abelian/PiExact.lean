/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 11:30:04 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.Pi
public import CatLib.CategoryTheory.PiLimits
public import Mathlib.CategoryTheory.Abelian.Exact

/-! # Abelian products and exact evaluation

Kernels and cokernels in a dependent product are computed pointwise.
In particular every projection is exact.
-/

@[expose] public section
noncomputable section
namespace CategoryTheory.PiAbelian
open Limits
set_option backward.isDefEq.respectTransparency false

variable {I : Type*} {M : I → Type*} [∀ i, Category (M i)]

scoped instance eval_preservesFiniteLimits [∀ i, HasFiniteLimits (M i)] (i : I) :
    PreservesFiniteLimits (Pi.eval M i) := ⟨fun _ _ _ => inferInstance⟩

scoped instance eval_preservesFiniteColimits [∀ i, HasFiniteColimits (M i)] (i : I) :
    PreservesFiniteColimits (Pi.eval M i) := ⟨fun _ _ _ => inferInstance⟩

variable [∀ i, Abelian (M i)] {X Y : ∀ i, M i}

/-- Monomorphisms can be tested one coordinate at a time. -/
theorem mono_iff (f : X ⟶ Y) : Mono f ↔ ∀ i, Mono (f i) :=
  ⟨fun _ i => inferInstanceAs (Mono ((Pi.eval M i).map f)),
    fun _ => ⟨fun _ _ h => funext fun i => (cancel_mono (f i)).mp (congrFun h i)⟩⟩

/-- Epimorphisms can be tested one coordinate at a time. -/
theorem epi_iff (f : X ⟶ Y) : Epi f ↔ ∀ i, Epi (f i) :=
  ⟨fun _ i => inferInstanceAs (Epi ((Pi.eval M i).map f)),
    fun _ => ⟨fun _ _ h => funext fun i => (cancel_epi (f i)).mp (congrFun h i)⟩⟩

/-- Abelian structure with the prescribed pointwise addition. -/
scoped instance abelian : Abelian (∀ i, M i) := by
  letI : HasFiniteLimits (∀ i, M i) := ⟨fun _ _ _ => inferInstance⟩
  letI : HasFiniteColimits (∀ i, M i) := ⟨fun _ _ _ => inferInstance⟩
  exact {
    normalMonoOfMono := fun {X Y} f hf => by
      have := (mono_iff f).mp hf
      let a (i : I) := normalMonoOfMono (f i)
      let g : Y ⟶ fun i => (a i).Z := fun i => (a i).g
      have w : f ≫ g = 0 := funext fun i => (a i).w
      refine ⟨⟨_, g, w, KernelFork.IsLimit.ofι' f w fun t ht => ?_⟩⟩
      let l (i : I) := KernelFork.IsLimit.lift' (a i).isLimit (t i) (congrFun ht i)
      exact ⟨fun i => (l i).val, funext fun i => (l i).property⟩
    normalEpiOfEpi := fun {X Y} f hf => by
      have := (epi_iff f).mp hf
      let a (i : I) := normalEpiOfEpi (f i)
      let g : (fun i => (a i).W) ⟶ X := fun i => (a i).g
      have w : g ≫ f = 0 := funext fun i => (a i).w
      refine ⟨⟨_, g, w, CokernelCofork.IsColimit.ofπ' f w fun t ht => ?_⟩⟩
      let l (i : I) := CokernelCofork.IsColimit.desc' (a i).isColimit (t i) (congrFun ht i)
      exact ⟨fun i => (l i).val, funext fun i => (l i).property⟩ }

end CategoryTheory.PiAbelian

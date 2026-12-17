/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:01:48 +08:00
-/
module

public import CatLib.HopfAlgebra.EnvelopingBracket
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Injectivity in the Poincaré–Birkhoff–Witt theorem

The insertion representation is faithful because applying a generator to
the empty word recovers its coordinates. In particular `ι` really identifies
any Lie algebra over a field with a Lie subalgebra of its enveloping algebra.
-/

@[expose] public section
noncomputable section
namespace UniversalEnvelopingAlgebra

namespace Ordered

variable {k L I : Type*} [CommRing k] [LieRing L] [LieAlgebra k L]
  [LinearOrder I] [WellFoundedLT I] (b : Module.Basis I k L)

/-- Acting on the empty word embeds the original Lie algebra as the words
of length one. Projecting onto these words gives the inverse on the image. -/
theorem representation_injective : Function.Injective (representation b) := by
  let empty : Words k I := word k ⟨[], by simp⟩
  let project : Words k I →ₗ[k] L :=
    Finsupp.linearCombination k fun w : Word I =>
      match w.val with
      | [i] => b i
      | _ => 0
  let ev := (LinearMap.applyₗ (R := k) (M₂ := Words k I) empty).comp (action b)
  have h : project.comp ev = LinearMap.id := by
    apply b.ext
    intro i
    change project (action b (b i) (word k ⟨[], by simp⟩)) = b i
    rw [action_prepend b i _ (by simp), word, Finsupp.linearCombination_single, one_smul]
  have recover (x : L) : project (representation b x empty) = x := DFunLike.congr_fun h x
  intro x y hxy
  rw [← recover x, ← recover y, hxy]

end Ordered

/-- Degree one of PBW. The canonical map of a Lie algebra into its universal
enveloping algebra is injective if its underlying module is free. This holds
in particular over every field, in arbitrary dimension and characteristic. -/
theorem ι_injective (k L : Type*) [CommRing k] [LieRing L] [LieAlgebra k L] [Module.Free k L] :
    Function.Injective (ι k (L := L)) := by
  obtain ⟨_, _⟩ := exists_wellFoundedLT (Module.Free.ChooseBasisIndex k L)
  exact ι_injective_of_injective k _ (Ordered.representation_injective (Module.Free.chooseBasis k L))

end UniversalEnvelopingAlgebra

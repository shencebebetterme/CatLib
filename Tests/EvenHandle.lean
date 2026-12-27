/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:35:26 +08:00
-/
import CatLib.Models.SlTwo.EvenHandle

/-! # Odd-level SU(2) handle bases and their spectra -/

open CatLib FusionCenter SlTwo SU2 Transitive ModularFunctor Bracket
open scoped Classical
attribute [local instance] CatLib.Transitive.numberedEven
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

example : (evenRibbon 1).IsModular ℂ := even_modular (by decide)
example : (evenRibbon 3).IsModular ℂ := even_modular (by decide)

example {A : ℂˣ} (h : IsPrimitiveRoot A 7) : loopEigen A 0 ≠ loopEigen A 4 := by
  intro e
  have := even_loopEigen_inj (by decide) h (by decide) (by decide) (by decide) (by decide) e
  contradiction

example {A : ℂˣ} (h : IsPrimitiveRoot A 5) :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ,
      letI := FusionCategory.conjugate (C := EvenPart 3) σ.toRingEquiv
      HasHandleBasis ℂ (evenRibbon 3) (evenLabels 3 (Fin.last _))
        (fun j => loopEigen A (evenWeight 3 j)) := by
  obtain ⟨σ,_,b⟩ := exists_even_handle_basis (k := 3) (by decide) h
  exact ⟨σ,b⟩

#print axioms CatLib.ModularFunctor.handleBasis_apply
#print axioms CatLib.ModularFunctor.handleBasis_vacuum
#print axioms CatLib.ModularFunctor.handleBasis_meridian
#print axioms CatLib.ModularFunctor.handleBasis_encircling
#print axioms CatLib.ModularFunctor.vacuumTorusCoordinates_encircling
#print axioms CatLib.ModularFunctor.conjugate_handle_basis
#print axioms CatLib.SlTwo.SU2.even_modular
#print axioms CatLib.SlTwo.SU2.even_last_ratio
#print axioms CatLib.SlTwo.SU2.even_loopEigen_inj
#print axioms CatLib.SlTwo.SU2.exists_even_handle_basis

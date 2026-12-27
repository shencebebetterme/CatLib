/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:30:30 +08:00
-/
import CatLib.ModularFunctor.HeegaardCoefficient
import CatLib.ModularFunctor.VacuumTorus
import CatLib.FusionCategory.Unitarity.Spherical.PositiveDefinite

/-! # Unitary gluing on surface blocks -/

open CategoryTheory MonoidalCategory CatLib CatLib.FusionCategory CatLib.ModularFunctor

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "u" => handlebodyState (C := C) ℂ

-- Any collection of handle operations fixing the vacuum attains the genus bound.
example (U : MonoidalUnitaryStructure C) (hU : U.IsPositiveDefinite) {s : ℝ} (hs : 0 < s)
    (g : ℕ) (f : Fin g → (handleObject (C := C) ℂ ⟶ handleObject ℂ))
    (hf : ∀ i, handleVacuum ℂ ≫ f i = handleVacuum ℂ) :
    ‖heegaardValue U s g (u g ≫ handlewiseMap ℂ g f)‖ = s ^ (1 - (g : ℤ)) := by
  rw [handlebodyState_handlewise ℂ g f hf, heegaardValue_double U hU,
    norm_zpow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]

-- Use the positive correction on a braided unitary fusion category.
example [BraidedCategory C] (h : FusionCategory.IsUnitary C) :
    ∃ U : MonoidalUnitaryStructure C, ∀ {s : ℝ}, 0 < s → ∀ g : ℕ,
      ∀ T : surfaceObject (C := C) ℂ g [] ⟶ surfaceObject ℂ g [], U.IsUnitaryHom T →
        ‖heegaardValue U s g (u g ≫ T)‖ ≤ s ^ (1 - (g : ℤ)) := by
  obtain ⟨U, hu, _⟩ := h.exists_isPositiveDefinite
  exact ⟨U.toMonoidalUnitaryStructure, fun hs g _ hT => heegaardValue_unitary _ hu hs g hT⟩

-- A scalar larger than 4 cannot have a presentation using only three handles at s = 1/2.
example {t : ℂ} (ht : 4 < ‖t‖) {g : ℕ} (h : ‖t‖ ≤ (1 / 2 : ℝ) ^ (1 - (g : ℤ))) :
    4 ≤ g := by
  by_contra! hg
  have hb := (heegaardScalar.bounds_of_genus_le (by norm_num) (by norm_num) h
    (n := 2) (by omega)).1
  norm_num at hb
  exact ht.not_ge hb

#print axioms handlebodyState_split
#print axioms heegaardValue_stabilize
#print axioms heegaardValue_bound
#print axioms heegaardValue_unitary
#print axioms heegaardScalar.log_genus_le
#print axioms heegaardScalar.bounds_of_genus_le

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 23:24:31 +08:00
-/
import papers.P20261213_Lin_Wang_Zheng_PivotalAndSpherical.Impl.Witt
import CatLib.FusionCategory.BosonAlgebra

open CategoryTheory CatLib Witt LinWangZheng

example {D : Witt.Model ℂ} (zero : classOf D = 0)
    (charge : SphericalChargeWithTrivialInvertibles D (-1)) :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : FusionCategory ℂ C),
      Nonempty (CenterEquivalence C D) ∧ ¬ AdmitsPivotalStructure C := by
  have h := centerObstruction_of_witt_zero zero charge
  obtain ⟨C,c,f,⟨e⟩⟩ := h.center
  exact ⟨C,c,f,⟨e⟩,h.no_pivot e⟩

#print axioms BosonAlgebra.connectedEtale
#print axioms spherical_of_trivial_center_invertibles
#print axioms Witt.conjugate_classOf
#print axioms Witt.dimRoot_conjugate_of_class_eq
#print axioms LinWangZheng.theorem_2_1_of_condensation

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:15:42 +08:00
-/
import CatLib.Modular.WZW.TensorCyclic

/-! # Cyclic tensor products and extensionality of intertwiners -/

open CatLib CategoryTheory MonoidalCategory QuantumGroup QuantumGroup.Lusztig
open scoped TensorProduct

section
variable {k ι : Type} [Field k] [CharZero k] {D : Datum k ι} (X Y Z : WeightModule D)
  (f g : X ⊗ Y ⟶ Z) (x : X.obj.V) (y : Y.obj.V)

example (hx : ∀ u, ∃ r, X.obj.ρ r x = u)
    (h : ∀ v : Y.obj.V, f.val.hom.hom (x ⊗ₜ[k] v) = g.val.hom.hom (x ⊗ₜ[k] v)) :
    f = g := WeightModule.tensor_hom_ext_left f g hx h

example (hy : ∀ v, ∃ r, Y.obj.ρ r y = v)
    (h : ∀ u : X.obj.V, f.val.hom.hom (u ⊗ₜ[k] y) = g.val.hom.hom (u ⊗ₜ[k] y)) :
    f = g := WeightModule.tensor_hom_ext_right f g hy h

end

open WZW WZW.DynkinType
variable {t : DynkinType} {k : ℕ} (a : Weight t k) (Y : t.WeightModules k) [Simple Y]

example {Z : t.WeightModules k} (f g : a.alcoveModule ⊗ Y ⟶ Z)
    (h : f.val.hom.hom (a.alcoveVector ⊗ₜ[ℂ] lowestVector Y) =
      g.val.hom.hom (a.alcoveVector ⊗ₜ[ℂ] lowestVector Y)) :
    f = g := WeightModule.hom_ext_of_cyclic f g (a.highest_lowest_cyclic Y) h

example {Z : t.WeightModules k} (f g : Y ⊗ a.alcoveModule ⟶ Z)
    (h : f.val.hom.hom (lowestVector Y ⊗ₜ[ℂ] a.alcoveVector) =
      g.val.hom.hom (lowestVector Y ⊗ₜ[ℂ] a.alcoveVector)) :
    f = g := WeightModule.hom_ext_of_cyclic f g (a.lowest_highest_cyclic Y) h

#print axioms FiniteModuleRep.tensor_generated_left
#print axioms FiniteModuleRep.tensor_generated_right
#print axioms WeightModule.tensor_hom_ext_left
#print axioms WeightModule.tensor_hom_ext_right
#print axioms Weight.highest_lowest_cyclic
#print axioms Weight.lowest_highest_cyclic

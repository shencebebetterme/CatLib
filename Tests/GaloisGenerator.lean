/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 13:42:22 +08:00
-/
import papers.P1997_Davydov_TwistingMonoidalStructures.Main

/-! # Changing the regular generator -/

noncomputable section
open CatLib CatLib.DavydovYetter
open CategoryTheory Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

universe u
open ModuleObjects.Diagonal ModuleObjects.Diagonal.Bar
variable {k H : Type u} [CommRing k] [Ring H] [HopfAlgebra k H]
open ModuleObjects.Diagonal.Bar.Galois
variable {V : Type*} [AddCommGroup V] [Module k V] [Module H V] [IsScalarTower k H V]
  [Coalgebra k V] (e f : H ≃ₗ[H] V) (h : ModuleCoalgebra k H V)
  (p : Function.Bijective (galoisMap k H V))

example : classAt e h p = classAt f h p := classAt_eq e f h p

include h p e in
example : ∃ u : H ≃ₗ[H] V, Coalgebra.counit (R := k) (u 1) = 1 :=
  exists_normal_generator e h p

#print axioms ModuleObjects.Diagonal.Bar.Galois.operation
#print axioms ModuleObjects.Diagonal.Bar.Galois.ModuleCoalgebra
#print axioms ModuleObjects.Diagonal.Bar.Galois.galoisMap
#print axioms ModuleObjects.Diagonal.Bar.Galois.galoisMap_formula
#print axioms ModuleObjects.Diagonal.Bar.Galois.onBoth
#print axioms ModuleObjects.Diagonal.Bar.Galois.transfer_equivariant
#print axioms ModuleObjects.Diagonal.Bar.Galois.transfer_galois
#print axioms ModuleObjects.Diagonal.Bar.Galois.transfer_bijective
#print axioms ModuleObjects.Diagonal.Bar.Galois.value_unit
#print axioms ModuleObjects.Diagonal.Bar.Galois.solution_inv
#print axioms ModuleObjects.Diagonal.Bar.Galois.solution_comul
#print axioms ModuleObjects.Diagonal.Bar.Galois.solution_counit
#print axioms ModuleObjects.Diagonal.Bar.Galois.counit_smul
#print axioms ModuleObjects.Diagonal.Bar.Galois.reconstruction
#print axioms ModuleObjects.Diagonal.Bar.Galois.exists_move
#print axioms ModuleObjects.Diagonal.Bar.Galois.change_generator
#print axioms ModuleObjects.Diagonal.Bar.Galois.classAt
#print axioms ModuleObjects.Diagonal.Bar.Galois.classAt_eq
#print axioms ModuleObjects.Diagonal.Bar.Galois.generator_normal
#print axioms ModuleObjects.Diagonal.Bar.Galois.exists_normal_generator

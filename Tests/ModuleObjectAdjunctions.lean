/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 11:56:09 +08:00
-/
import papers.P1997_Davydov_TwistingMonoidalStructures.Main

/-! # The regular module, its dual and the right adjunction -/

noncomputable section
open CatLib CatLib.DavydovYetter
open CategoryTheory Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

open ModuleObjects
open scoped DualNumber CatLib.ModuleObjects.Dual
universe u
variable (k : Type u) [CommRing k] (K : Type*) [Ring K] [Algebra k K]
  (C : Type*) [Category* C] [Preadditive C] [Linear k C] [HasFiniteBiproducts C] [HasCokernels C]

example (p : DualFamily k K) : p.free C ⊣ ModuleObjects.forget k K C := p.adjunction C

example (p : DualFamily k K) : ModuleObjects.forget k K C ⊣ p.cofree C := p.coadjunction C

example (p : DualFamily k K) :
    Nonempty (ModuleObjects.forget k K (ModuleCat.{u} k) ⊣ p.free (ModuleCat.{u} k)) ↔
      ∃ l : K →ₗ[k] k, Function.Bijective (form l) :=
  (SquareZero.module_criterion k p).trans (frobenius_iff_form k K)

example [Nontrivial k] (p : DualFamily k (SquareZero.Plane k)) :
    ¬ Nonempty (ModuleObjects.forget k _ (ModuleCat.{u} k) ⊣ p.free (ModuleCat.{u} k)) :=
  fun h => SquareZero.not_frobenius k ((SquareZero.module_criterion k p).mp h)

example (p : DualFamily k k[ε]) : Nonempty (ModuleObjects.forget k k[ε] C ⊣ p.free C) :=
  p.right_of_frobenius C (SquareZero.dual_frobenius k)

#print axioms ModuleObjects
#print axioms ModuleObjects.comm
#print axioms ModuleObjects.forget
#print axioms ModuleObjects.lift
#print axioms ModuleObjects.lift_ρ
#print axioms ModuleObjects.lift_forget
#print axioms ModuleObjects.DualFamily
#print axioms ModuleObjects.DualFamily.ofProjective
#print axioms ModuleObjects.DualFamily.sum
#print axioms ModuleObjects.DualFamily.projector
#print axioms ModuleObjects.DualFamily.idempotent
#print axioms ModuleObjects.DualFamily.obj
#print axioms ModuleObjects.DualFamily.ι_desc
#print axioms ModuleObjects.DualFamily.hom_ext
#print axioms ModuleObjects.DualFamily.ι_π
#print axioms ModuleObjects.DualFamily.image_resolution
#print axioms ModuleObjects.DualFamily.map_ext
#print axioms ModuleObjects.DualFamily.ι_left
#print axioms ModuleObjects.DualFamily.free
#print axioms ModuleObjects.DualFamily.ι_induce
#print axioms ModuleObjects.DualFamily.freeHom
#print axioms ModuleObjects.DualFamily.adjunction
#print axioms ModuleObjects.DualFamily.dual
#print axioms ModuleObjects.DualFamily.ι_ev
#print axioms ModuleObjects.DualFamily.collect_ev
#print axioms ModuleObjects.DualFamily.shift_ev
#print axioms ModuleObjects.DualFamily.cofree
#print axioms ModuleObjects.DualFamily.coinduce_ev
#print axioms ModuleObjects.DualFamily.cofreeHom
#print axioms ModuleObjects.DualFamily.coadjunction
#print axioms ModuleObjects.DualFamily.changeIso
#print axioms ModuleObjects.DualFamily.ιEquiv
#print axioms ModuleObjects.IsFrobenius
#print axioms ModuleObjects.DualFamily.freeCofreeIso
#print axioms ModuleObjects.DualFamily.right_of_frobenius
#print axioms ModuleObjects.DualFamily.right_iff_frobenius
#print axioms ModuleObjects.frobenius_iff_form
#print axioms ModuleObjects.SquareZero.dual_frobenius
#print axioms ModuleObjects.SquareZero.coordinates
#print axioms ModuleObjects.SquareZero.not_frobenius
#print axioms ModuleObjects.SquareZero.module_criterion
#print axioms ModuleObjects.SquareZero.counterexample
#print axioms ModuleObjects.SquareZero.dual_adjunction

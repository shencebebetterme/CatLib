/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 13:42:22 +08:00
-/
import papers.P1997_Davydov_TwistingMonoidalStructures.Main

/-! # The pointed kernel for endomorphisms on ordinary tensor powers -/

noncomputable section
open CatLib CatLib.DavydovYetter
open CategoryTheory Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

universe u
open ModuleObjects.Diagonal ModuleObjects.Diagonal.Bar
variable {k H : Type u} [CommRing k] [Ring H] [Bialgebra k H]
open ModuleObjects.Diagonal.Bar.Outer

example (x : Source k H) : x ∈ Outer.kernel k H ↔ forgetH k H x = 1 := Outer.mem_kernel x

example : Outer.kernel k H ≃* (out k H).ker := kernelEquiv k H

#print axioms ModuleObjects.Diagonal.Bar.Outer.ambient_gauge
#print axioms ModuleObjects.Diagonal.Bar.Outer.ambient_mem
#print axioms ModuleObjects.Diagonal.Bar.Outer.unary_mem
#print axioms ModuleObjects.Diagonal.Bar.Outer.invariant
#print axioms ModuleObjects.Diagonal.Bar.Outer.cocycle
#print axioms ModuleObjects.Diagonal.Bar.Outer.toH
#print axioms ModuleObjects.Diagonal.Bar.Outer.embed_boundary
#print axioms ModuleObjects.Diagonal.Bar.Outer.same_kernel
#print axioms ModuleObjects.Diagonal.Bar.Outer.forgetClass_eq
#print axioms ModuleObjects.Diagonal.Bar.Outer.mem_range
#print axioms ModuleObjects.Diagonal.Bar.Outer.barKernelEquiv
#print axioms ModuleObjects.Diagonal.Bar.Outer.forgetH
#print axioms ModuleObjects.Diagonal.Bar.Outer.kernel
#print axioms ModuleObjects.Diagonal.Bar.Outer.mem_kernel
#print axioms ModuleObjects.Diagonal.Bar.Outer.kernelEquiv
#print axioms ModuleObjects.Diagonal.Bar.Outer.kernelEquiv_apply
#print axioms ModuleObjects.Diagonal.Bar.Outer.underlyingTwo_app
#print axioms ModuleObjects.Diagonal.Bar.Outer.underlyingTwo_cycle
#print axioms ModuleObjects.Diagonal.Bar.Outer.forgetH_mk

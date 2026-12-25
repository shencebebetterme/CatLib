/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 13:39:11 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Diagonal.Bar.Outer.Pointed


/-! # Outer automorphisms and the kernel on actual tensor powers
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects.Diagonal.Bar.Outer
open CategoryTheory Category Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
open scoped TensorProduct
variable {k H : Type u} [CommRing k] [Ring H] [Bialgebra k H]
open CatLib.TensorNerve Coalgebra
local notation "𝒱" => Ground k
local notation "𝒞" => ModuleObjects k H (Ground k)
local notation "U" => forget k H (Ground k)
open SimplexCategory Simplicial
variable {l m n : ℕ}
open CatLib.Cosimplicial
local notation "T₂" => H ⊗[k] H
local notation "T₃" => H ⊗[k] (H ⊗[k] H)
local notation "Δ" => Bialgebra.comulAlgHom k H
local notation "ε" => Bialgebra.counitAlgHom k H
local notation "ι" => BialgHom.id k H
local notation "A" => units (algebra k H)
local notation "B" => units (invariants (BialgHom.id k H))
local notation "j" => embed (BialgHom.id k H)
local notation "I" => 𝟭 (Modules k H)

variable (k H)

def toInvariant : GroupIso (powerGroup I) B := restrictGroup ι

abbrev Source := CohomologyGroup (group_two_commutative (Modules k H)) (m := 1) (le_refl 2)

def sourceCoordinates : Source k H ≃* HId k H :=
  (toInvariant k H).quotient (group_two_commutative (Modules k H)) (bound k H)
    (m := 1) (le_refl 2) (le_refl 2)

/-- The pointed map induced on second cohomology by forgetting H-linearity. -/
def forgetH : Source k H → H₂ k H :=
  classes k H ∘ forgetClass k H ∘ sourceCoordinates k H

/-- Its kernel, defined as a subgroup via the image of conjugating units. -/
def kernel : Subgroup (Source k H) :=
  (toH k H).range.comap (sourceCoordinates k H).toMonoidHom

variable {k H}

theorem mem_kernel (x : Source k H) : x ∈ kernel k H ↔ forgetH k H x = 1 := by
  change sourceCoordinates k H x ∈ (toH k H).range ↔
    classes k H (forgetClass k H (sourceCoordinates k H x)) = 1
  rw [mem_range]
  have e : classes k H 1 = 1 :=
    (groupComparison k H).classes_one (groupComm k H) (group_one_commutative U)
      (le_refl 1) (le_refl 1)
  exact ⟨fun t => (congrArg (classes k H) t).trans e, fun t =>
    (classes k H).injective (t.trans e.symm)⟩

variable (k H)

def kernelCoordinates : kernel k H ≃* (toH k H).range where
  toEquiv := Equiv.subtypeEquiv (sourceCoordinates k H).toEquiv (fun _ => Iff.rfl)
  map_mul' a b := Subtype.ext (map_mul (sourceCoordinates k H) a.val b.val)

/-- Davydov, §8 p. 22, as an isomorphism of groups. -/
def kernelEquiv : kernel k H ≃* (out k H).ker :=
  (kernelCoordinates k H).trans (barKernelEquiv k H)

/-- The comparison sends the invariant class of (a ⊗ a) Δ(a)⁻¹ to the
outer class of conjugation by a. -/
theorem kernelEquiv_apply (a : lifts k H) :
    (kernelEquiv k H ((kernelCoordinates k H).symm ⟨toH k H a, ⟨a,rfl⟩⟩)).val = project k H a := by
  rw [kernelEquiv, MulEquiv.trans_apply, MulEquiv.apply_symm_apply, barKernelEquiv_apply]

end CatLib.ModuleObjects.Diagonal.Bar.Outer

/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 12:42:15 +08:00
-/
module

public import CatLib.Algebra.Cosimplicial.Tangent.DeformationSpace
public import CatLib.Algebra.Cosimplicial.Tangent.Orbits


/-! # The full fibre of reduction in automorphism coordinates
-/

@[expose] public section
noncomputable section
namespace CatLib.Cosimplicial.Tangent
open CategoryTheory SimplexCategory Simplicial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {R : Type*} [CommRing R]

variable {E : CosimplicialObject (AlgCat.{u} R)}
  {A : CosimplicialObject GrpCat.{v}} {B : CosimplicialObject GrpCat.{w}}
  (e : GroupIso (units (extend E)) A) (b : GroupIso (units E) B)
  {I J : SimplexCategory} {m n : ℕ}

variable (h : CommutativeTo n E) (t : m ≤ n)

/-- Reduction of equivalence classes in the specified coordinates. -/
def specializeClasses : Cohomology (e.commutative (unitBound h)) t →
    Cohomology (b.commutative (CommutativeTo.units h)) t :=
  b.classes _ _ t t ∘ reduction h t ∘ (e.classes _ _ t t).symm

theorem specialize_cycle {a : A.obj ⦋m⦌} (ha : Cycle A a) : Cycle B (specialize e b _ a) := by
  obtain ⟨x,rfl⟩ := (e.app _).surjective a
  rw [specialize_apply, b.cycle_iff]
  exact map_cycle _ ((e.cycle_iff _).mp ha)

theorem specializeClasses_apply (a : Cocycles A (m+1)) :
    specializeClasses e b h t (classOf _ t a) =
      classOf _ t ⟨specialize e b _ a.val, specialize_cycle e b a.property⟩ := rfl

/-- The point-set fibre of the actual class map. -/
abbrev DeformationFibre := {x // specializeClasses e b h t x = 1}

def changeFibre : Fibre h t ≃ DeformationFibre e b h t :=
  Equiv.subtypeEquiv (e.classes (unitBound h) (e.commutative (unitBound h)) t t) (fun x => by
    simp only [specializeClasses, Function.comp_apply, Equiv.symm_apply_apply]
    rw [← b.classes_one (CommutativeTo.units h) (b.commutative (CommutativeTo.units h)) t t,
      (b.classes _ _ t t).injective.eq_iff])

/-- The unrestricted fibre is the orbit set of the undeformed stabilizer. -/
def orbitFibre : Quotient (orbitSetoid h t) ≃ DeformationFibre e b h t :=
  (fibreEquiv h t).trans (changeFibre e b h t)

/-- The canonical map to the unrestricted fibre. -/
def comparison : H E (m+1) → DeformationFibre e b h t :=
  changeFibre e b h t ∘ compare h t

theorem comparison_iff :
    Function.Bijective (comparison e b h t) ↔
      ∀ c : Stabilizer h t, ∀ x : H E (m+1), residual h t c x = x :=
  ((changeFibre e b h t).bijective.of_comp_iff' _).trans (compare_bijective_iff h t)

theorem comparison_cls (x : Z E (m+1)) :
    (comparison e b h t (cls E _ x)).val =
      classOf (e.commutative (unitBound h)) t ⟨(expEquiv e b _ x).val,(expEquiv e b _ x).property.1⟩ := by
  rw [comparison, Function.comp_apply, compare_cls]
  rfl

/-- The full comparison in the central range. -/
def comparisonEquiv (d : m+1 ≤ cutoff n) : H E (m+1) ≃ DeformationFibre e b h t :=
  (fullEquiv h t d).trans (changeFibre e b h t)

end CatLib.Cosimplicial.Tangent

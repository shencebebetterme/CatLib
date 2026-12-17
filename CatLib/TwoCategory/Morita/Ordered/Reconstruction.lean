/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:15:33 +08:00
-/
module

public import CatLib.TwoCategory.Morita.Ordered.Watts

/-! # Reconstruction by the internal end of a generator

A full reflective right submodule of the regular ordered module is
equivalent to the category of internal left modules over an algebra of
the ambient Gray monoid. Both adjoints must commute with translations.
Conversely every such algebra gives a reflection by the free module
adjunction. No semisimplicity or commutativity is used.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Gray.Ordered
open CategoryTheory
open scoped Bicategory
set_option backward.isDefEq.respectTransparency false
variable {P : Type*} [PartialOrder P] [Monoid P] [MulLeftMono P] [MulRightMono P]
    {X Y Z W : Type*} [PartialOrder X] [PartialOrder Y] [PartialOrder Z] [PartialOrder W]
    {a b c d : P}

open RightAction
variable {R : RightAction P X}

/-- A full reflective right submodule of the regular module. -/
structure Reflection (R : RightAction P X) where
  /-- Equivariant reflection. -/
  π : (RightAction.regular P).Maps R
  /-- Equivariant inclusion. -/
  ι : R.Maps (RightAction.regular P)
  /-- Reflection is left adjoint to inclusion. -/
  adj : GaloisConnection π.val ι.val
  /-- The counit is invertible. -/
  retract : ∀ x, π.val (ι.val x) = x

namespace Reflection
variable (r : Reflection R)

/-- The image of the unit generates by translations. -/
def generator := r.π.val 1

theorem orbit (p : P) : R.act r.generator p = r.π.val p :=
  (r.π.property 1 p).symm.trans (congrArg r.π.val (one_mul p))

/-- The internal hom out of the generator, computed by the inclusion. -/
def internalHom (x : X) : P := r.ι.val x

theorem represents (x : X) (p : P) : R.act r.generator p ≤ x ↔ p ≤ r.internalHom x := by
  rw [orbit]
  exact r.adj p x

theorem generates (x : X) : R.act r.generator (r.internalHom x) = x :=
  (r.orbit _).trans (r.retract x)

/-- The internal end underlies the closure operator of the reflection. -/
theorem closure (p : P) :
    r.internalHom r.generator * p = r.internalHom (r.π.val p) :=
  (r.ι.property r.generator p).symm.trans (congrArg r.ι.val (r.orbit p))

theorem fixes (x : X) :
    r.internalHom r.generator * r.internalHom x = r.internalHom x :=
  (r.closure _).trans (congrArg r.ι.val (r.retract x))

/-- Composition and identity make the representing end an actual Gray algebra. -/
def internalEnd : Gray.Algebra (gray P) ⟨r.internalHom r.generator⟩ :=
  algebra (r.adj.le_u_l 1) (r.fixes _).le

/-- Send each object to its internal hom as a left module. -/
def comparison : R.Maps (modules r.internalEnd) :=
  ⟨{ toFun := fun x => ⟨r.internalHom x, action r.internalEnd (r.fixes x).le⟩
     monotone' := fun _ _ h => r.ι.val.monotone h },
   fun x p => module_ext (r.ι.property x p)⟩

/-- The inverse sends the underlying object to its reflection. -/
def realize : (modules r.internalEnd).Maps R :=
  ⟨{ toFun := fun M => r.π.val M.obj
     monotone' := fun _ _ h => r.π.val.monotone h },
   fun M p => r.π.property M.obj p⟩

@[simp] theorem comparison_realize (M : Module r.internalEnd) :
    r.comparison.val (r.realize.val M) = M :=
  module_ext ((r.closure M.obj).symm.trans (fixed M))

@[simp] theorem realize_comparison (x : X) : r.realize.val (r.comparison.val x) = x :=
  r.retract x

/-- The reconstruction is an equivalence by actual module functors. -/
def reconstruction : X ≃o Module r.internalEnd where
  toFun := r.comparison.val
  invFun := r.realize.val
  left_inv := r.realize_comparison
  right_inv := r.comparison_realize
  map_rel_iff' := by
    intro x y
    change r.comparison.val x ≤ r.comparison.val y ↔ x ≤ y
    refine ⟨fun h => ?_, fun h => r.comparison.val.monotone h⟩
    simpa only [realize_comparison] using r.realize.val.monotone h

/-- Every category of internal left modules is such a reflection. -/
def ofAlgebra (S : Gray.Algebra (gray P) ⟨a⟩) : Reflection (modules S) where
  π := ⟨⟨free S, (free_gc S).monotone_l⟩, fun p q => module_ext (mul_assoc a p q).symm⟩
  ι := ⟨⟨Module.obj, (free_gc S).monotone_u⟩, fun _ _ => rfl⟩
  adj := free_gc S
  retract M := module_ext (fixed M)

/-- The internal end recovers the given algebra carrier. -/
@[simp] theorem recover (S : Gray.Algebra (gray P) ⟨a⟩) :
    (ofAlgebra S).internalHom (ofAlgebra S).generator = a :=
  mul_one a

end Reflection

end CatLib.TwoCategory.Gray.Ordered

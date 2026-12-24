/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 02:33:39 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Relative.CoverLine
public import CatLib.CategoryTheory.Homological.Relative.ShiftEquiv

/-! # Maps from the kernel of a relative cover

When the underlying endomorphisms are scalars, the first self-extension
group of an object identifies with maps from the kernel of its cover.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {C D : Type*} [Category* C] [Category* D] [Abelian C]
  {U : C ⥤ D} {P Q V : C} {p : P ⟶ V} {q : Q ⟶ V}
open Module
variable [Preadditive D] {L : D ⥤ C} (a : L ⊣ U)
  (k : Type*) [Field k] [Linear k C] [Linear k D] [U.Linear k]
  (one : finrank k (U.obj V ⟶ U.obj V) = 1)

variable [U.Faithful] [U.Additive] {K : C} {i : K ⟶ P}
  (c : IsRelativeCover U p) (finite : HasFiniteLength P) (h : AllowableExact U i p)

namespace IsRelativeCover

include c finite one h a in
omit [U.Faithful] [U.Additive] in
theorem restriction_zero (f : P ⟶ V) : i ≫ f = 0 := by
  obtain ⟨x, rfl⟩ := c.scalar a k one finite f
  rw [Linear.comp_smul, h.zero, smul_zero]

/-- For a relative cover the quotient in degree one has trivial denominator. -/
def kernelEquiv : (K ⟶ V) ≃ₗ[k] Bar.relativeExt a V k V 1 := by
  refine LinearEquiv.ofBijective (h.quotientMap a k V) ⟨?_, h.quotientMap_surjective a k V c.projective⟩
  rw [← LinearMap.ker_eq_bot, h.ker_quotientMap, LinearMap.range_eq_bot]
  ext f
  exact c.restriction_zero a k one finite h f

end IsRelativeCover

end CatLib

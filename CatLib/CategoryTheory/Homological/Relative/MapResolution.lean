/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 02:11:04 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Relative.TensorIdeal
public import CatLib.CategoryTheory.Homological.Bar.Resolution

/-! # Applying an exact functor to a relative resolution
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Augmented

variable {C E : Type*} [Category* C] [Category* E]
  [Preadditive C] [Preadditive E] (P : Augmented C)
  (L : C ⥤ E) [L.PreservesZeroMorphisms]

/-- Apply a functor including at the augmentation. -/
def map : Augmented E where
  obj n := L.obj (P.obj n)
  d n := L.map (P.d n)
  square n := by rw [← L.map_comp, P.square, L.map_zero]

end Augmented

namespace Augmented.Resolves

variable {C D E H : Type*} [Category* C] [Category* E] [Category* D] [Category* H]
  [Abelian C] [Abelian E] {P : Augmented C} {U : C ⥤ D} {V : E ⥤ H}
  {L : C ⥤ E} [L.PreservesZeroMorphisms] [L.PreservesHomology] [L.PreservesEpimorphisms]
  (hP : P.Resolves U)
include hP

theorem map
    (hp : ∀ ⦃X : C⦄, IsProjectiveRelativeTo U X → IsProjectiveRelativeTo V (L.obj X))
    (ha : ∀ ⦃X Y : C⦄ ⦃f : X ⟶ Y⦄, Allowable U f → Allowable V (L.map f)) :
    (P.map L).Resolves V where
  projective n := hp (hP.projective n)
  allowable n := ha (hP.allowable n)
  epi := by
    let := hP.epi
    exact inferInstanceAs (Epi (L.map (P.d 0)))
  exact n := (hP.exact n).map L

end Augmented.Resolves

end CatLib

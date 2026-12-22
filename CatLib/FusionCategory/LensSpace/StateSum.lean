/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 19:35:04 +08:00
-/
module

public import CatLib.FusionCategory.LensSpace.LowFraming

/-! # State sums on the standard skeleta of L(j,1)

Use the sphere–torus skeleton of S¹ × S², the sphere skeleton of S³,
and the disk with a cyclically identified boundary for j ≥ 2. Each
contraction uses the region weights, edge duality and ball normalization
of Turaev–Virelizier, arXiv:1006.3501, formula (9).
-/

@[expose] public section
noncomputable section
namespace CatLib.LensSpace
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (p : PivotalStructure C)

/-- The input of the state sum consists only of the pivotal category and
a framing. The positive-degree disk uses the canonical resolution from
a simple decomposition of the tensor word. -/
def stateSum : ℕ → ℂ
  | 0 => product p
  | 1 => sphere p
  | m+2 => disk p m (fun i => resolve (sheets i.rep (m+1)))

theorem resolution_independent (m : ℕ)
    (R : ∀ i : SimpleClass C, Resolution (sheets i.rep (m+1))) :
    disk p m R = stateSum p (m+2) := by
  simp only [stateSum,disk,edge_eq]

variable [RigidCategory (Center C)] [IsFusionCategory ℂ (Center C)]
    [Fintype (SimpleClass (Center C))] (r : RibbonStructure (Center C))

/-- State-sum/surgery comparison for the complete lens sequence, including
the two small framings. Only the ribbon structure induced by the given
spherical pivot is used. -/
theorem surgery (hs : p.IsSpherical) (ht : CenterTwistInducedBy p r.toBraidingTwist)
    (j : ℕ) : stateSum p j = numerator r j / volume p ^ 2 := by
  match j with
  | 0 => exact product_surgery p r ht hs
  | 1 => exact sphere_surgery p r ht hs
  | _+2 => exact disk_surgery p r ht hs _ _

end CatLib.LensSpace

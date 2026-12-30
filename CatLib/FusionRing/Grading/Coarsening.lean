/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen, shence
Created: 2026-12-30 12:34:30 +08:00
-/
module

public import CatLib.FusionRing.Grading.UniversalGrading

/-! # Coarsening gradings by homomorphisms -/

@[expose] public section
namespace CatLib.PositiveBasis.Grading

variable {ι A G H K : Type*} [Ring A] {B : PositiveBasis ι A}
    [Group G] [Group H] [Group K] (d : B.Grading G) (p : G →* H)

/-- Change the degree group by a homomorphism, allowing unused degrees. -/
def coarsen : B.Grading H where
  degree i := p (d.degree i)
  mul_degree i j l h := by rw [d.mul_degree _ _ _ h, map_mul]

@[simp] theorem coarsen_degree (i : ι) : (d.coarsen p).degree i = p (d.degree i) := rfl

theorem coarsen_comp (q : H →* K) :
    (d.coarsen p).coarsen q = d.coarsen (q.comp p) := rfl

theorem lift_coarsen : (d.coarsen p).lift B = p.comp (d.lift B) :=
  ((d.coarsen p).lift_unique B _ fun i => by simp).symm

/-- Every grading is obtained from the universal one by its lift. -/
theorem universal_coarsen_lift : B.universalGrading.coarsen (d.lift B) = d := by
  have h : (B.universalGrading.coarsen (d.lift B)).degree = d.degree :=
    funext (d.lift_degree B)
  cases d
  rw [coarsen, mk.injEq]
  exact h

end CatLib.PositiveBasis.Grading

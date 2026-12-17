/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:53:44 +08:00
-/
module

public import CatLib.FusionCategory.Grading.TwoPrimeTransparent

/-! # Tannakian reduction in a nondegenerate category of two-prime dimension

In the proof of EGNO 9.15.9 take the centralizer T of the whole
pointed part. This is the adjoint subcategory, so when it has dimension
at most two the original category is nilpotent. Otherwise all
invertibles of T are transparent in T, allowing a direct application
of the Burnside argument without choosing a nondegenerate complement.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type 1} [CategoryTheory.Category.{0} C] [BraidedFusionCategory k C]

namespace ClosedSimpleClasses

omit [CharZero k] in
/-- For a category containing all invertibles, their centralizer has
only transparent invertibles. -/
theorem transparent_invertibles_in_centralizer
    [Fintype (SimpleClass C)] (B : ClosedSimpleClasses k C) (inc : invertibles k C ≤ B) :
    letI := BraidedFusionCategory.ofExisting k B.centralizer.Category
    ∀ i : SimpleClass B.centralizer.Category, IsTensorInvertible i.rep →
      ∀ Y, Centralizes i.rep Y := by
  let T := B.centralizer
  let := BraidedFusionCategory.ofExisting k T.Category
  intro i inv Y
  apply (centralizes_map_iff T.property.ι _ _).mp
  have mem : B.property i.rep.obj := by
    apply (property_le_iff _ _).mpr inc
    rw [invertibles_property]
    exact fun P _ _ h => h _ (inv.map T.property.ι)
  have hY : B.centralizer.property Y.obj := Y.property
  have h : braidedCentralizer B.property Y.obj :=
    Eq.mp (congrFun (centralizerClasses_property k B.property) Y.obj) hY
  exact (h i.rep.obj mem).symm

end ClosedSimpleClasses

theorem nilpotent_or_tannakian_of_two_prime_dimension
    (nd : IsMugerNondegenerate C) (integral : IsIntegralFusion (C := C) k)
    {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (total : fusionGlobalFPDim (C := C) k = (p ^ a * q ^ b : ℕ)) :
    IsNilpotentFusion C ∨ HasNontrivialTannakianSubcategory k C := by
  let := SimpleClass.fintype k C
  let B := ClosedSimpleClasses.invertibles k C
  let T := B.centralizer
  let := BraidedFusionCategory.ofExisting k T.Category
  have sub := T.integral_of_ambient integral
  by_cases large : 2 < T.fpDim
  · right
    obtain ⟨i,j,dim⟩ := T.two_prime_dimension integral hp hq total
    have tan := tannakian_of_two_prime_transparent_invertibles sub
      (B.transparent_invertibles_in_centralizer le_rfl) large hp hq dim
    exact tan.map { F := T.property.ι, ff := T.property.fullyFaithfulι }
  · left
    have small : T.fpDim < 4 := lt_of_le_of_lt (not_lt.mp large) (by norm_num)
    apply T.nilpotent_of_adjoint_le (nilpotent_of_pointed (k := k) (sub.pointed_of_small small))
    unfold T B
    rw [ClosedSimpleClasses.centralizer,centralizerClasses_property,
      ClosedSimpleClasses.invertibles_property,(adjoint_pointed_centralizers (k := k) nd).2]

end CatLib

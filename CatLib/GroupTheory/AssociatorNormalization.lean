/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 16:20:10 +08:00
-/
module

public import CatLib.GroupTheory.AssociatorCoboundary
public import CatLib.GroupTheory.AssociatorTransgression

/-! # Normalizing a multiplicative three-cocycle

The two-cochain j(a,b) = ω(1,1,b)/ω(a,1,1) absorbs the unit constraints.
The pentagon then forces both outer normalizations.
-/

@[expose] public section
namespace CatLib

/-- Normalization of a three-cocycle is preserved by pullback. -/
theorem IsNormalizedAssociator.comap {G K A : Type*} [Group G] [Group K] [CommGroup A]
    {ω : K → K → K → A} (n : IsNormalizedAssociator ω) (f : G →* K) :
    IsNormalizedAssociator (fun x y z => ω (f x) (f y) (f z)) := by
  constructor <;> intros <;> simp [n.left,n.middle,n.right]

namespace IsAssociatorCocycle
variable {G A : Type*} [Group G] [CommGroup A] {ω : G → G → G → A}
    (h : IsAssociatorCocycle ω)
include h

/-- A three-cocycle is normalized as soon as ω(a,1,b) = 1. -/
theorem normalized_of_middle (m : ∀ a b, ω a 1 b = 1) : IsNormalizedAssociator ω := by
  refine ⟨?_,m,?_⟩
  · intro a b
    simpa [m] using (h 1 1 a b).symm
  · intro a b
    simpa [m] using (h a b 1 1).symm

/-- Every associator admits a normalized representative η with ω = η · δj. -/
theorem exists_normalized :
    ∃ η, IsAssociatorCocycle η ∧ IsNormalizedAssociator η ∧ AssociatorCohomologous ω η := by
  let j (a b : G) := ω 1 1 b / ω a 1 1
  let η (a b c : G) := ω a b c / associatorCoboundary j a b c
  have coc : IsAssociatorCocycle η := by
    intro a b c d
    simp only [η,div_mul_div_comm,h a b c d,associatorCoboundary_isCocycle j a b c d]
  refine ⟨η,coc,coc.normalized_of_middle ?_,j,fun a b c => (div_mul_cancel _ _).symm⟩
  intro a b
  have e : ω 1 1 1 = 1 := by simpa using (h.unit_scalars 1 1).symm
  have p : ω a 1 b = ω a 1 1 * ω 1 1 b := by
    rw [← h.unit_scalars a b,inv_mul_cancel_right]
  simp [η,associatorCoboundary,j,p,e,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc]

end IsAssociatorCocycle
end CatLib

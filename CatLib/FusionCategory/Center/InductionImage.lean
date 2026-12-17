/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 02:20:40 +08:00
-/
module

public import CatLib.FusionCategory.Center.AlgebraDescent
public import CatLib.FusionCategory.Center.CanonicalPreservation
public import CatLib.FusionCategory.Center.UniqueBraidedLift

/-! # Image of the induction map on tensor autoequivalences -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
  (E : LinearBraidedEquivalence k (Center C) (Center C))
attribute [local instance] centerRigid FusionCategory.center
local notation "U" => Center.forget C

/-- If the underlying functors agree monoidally, the lift agrees with induction. -/
theorem isInduced_iff (P : C ⥤ C) [P.Monoidal] [P.IsEquivalence] [P.Additive] [P.Linear k] :
    E.Isomorphic (linearMapEquivalence P) ↔
      MonoidallyIsomorphic (E.equiv.functor ⋙ U) ((U) ⋙ P) := by
  change MonoidallyIsomorphic E.equiv.functor (mapEquivalence P) ↔ _
  constructor
  · intro h
    exact (h.whiskerRight (U)).trans (mapEquivalence_forget P)
  · intro h
    exact monoidallyIsomorphic_of_forget _ _ (center_dominant k E.equiv.functor)
      (h.trans (mapEquivalence_forget P).symm)

theorem induced_of_algebra (i : transportedAlgebra E ≅ canonicalAlgebra k C) :
    ∃ (P : C ⥤ C) (_ : P.Monoidal) (_ : P.IsEquivalence) (_ : P.Additive) (_ : P.Linear k),
      E.Isomorphic (linearMapEquivalence P) := by
  obtain ⟨P,m,e,l,t⟩ := descend_of_algebra E i
  let : P.Additive := Functor.additive_of_preserves_binary_products _
  exact ⟨P,m,e,inferInstance,l,(isInduced_iff E P).mpr t⟩

/-- The image of induction is precisely the stabilizer of the canonical
algebra, for any fusion category in characteristic zero. -/
theorem induction_image [CharZero k] :
    Nonempty (transportedAlgebra E ≅ canonicalAlgebra k C) ↔
    ∃ (P : C ⥤ C) (_ : P.Monoidal) (_ : P.IsEquivalence) (_ : P.Additive) (_ : P.Linear k),
      E.Isomorphic (linearMapEquivalence P) := by
  refine ⟨fun ⟨i⟩ => induced_of_algebra E i,?_⟩
  rintro ⟨P,m,e,d,l,⟨i,t⟩⟩
  exact ⟨(Functor.mapMonNatIso i).app (canonicalAlgebra k C) ≪≫ canonicalIso (k := k) P⟩

end CatLib.FusionCenter

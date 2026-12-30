/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 22:52:14 +08:00
-/
module

public import CatLib.HopfAlgebra.Cohomology.Pointed
public import CatLib.HopfAlgebra.SkewFamily.Linking.Linear

/-! # Finite generation for pointed liftings of quantum linear spaces

The dual family has transposed braiding. Symmetry between distinct letters
is unchanged by transposition, so the root presentation can be constructed
on both sides. No presentation, dimension formula or hypothesis that the
first layer generates the algebra is needed.
-/

@[expose] public section
noncomputable section
namespace CatLib.HopfCohomology

open Pointed

universe u
variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H]
  [IsAlgClosed k] [CharZero k] [FiniteDimensional k H]

/-- A maximal family with the braiding of a quantum linear space suffices. -/
theorem of_quantumLinear {Γ : Type*} [CommGroup Γ] [Fintype Γ] {m : ℕ}
    {F : SkewFamily k H Γ (Fin m)} (hp : IsPointedCoalgebra k H) (hF : F.IsMaximal)
    (hG : ∀ g, IsGroupLikeElem k g → g ∈ Set.range F.group)
    (horder : ∀ p : ℕ, p.Prime → p < 11 → ¬p ∣ Nat.card Γ)
    (h : IsQuantumLinear F.braiding) : FiniteGeneration k H := by
  classical
  let := F.moduleFinite_nullQuotient
  obtain ⟨T⟩ := CartanTypeDatum.nonempty (F.toDatum.isLargeBraiding horder)
  obtain ⟨P⟩ := F.rootPresentation_of_isQuantumLinear T horder h
  refine of_isMaximal_of_rootPresentations hp hF hG P ?_
  intro A _ _ _ F' hbr T'
  apply F'.rootPresentation_of_isQuantumLinear T'
  · rw [CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity]
    exact horder
  · intro i j hij
    rw [hbr, hbr]
    exact h j i hij.symm

/-- A criterion on independent skew primitives. This includes all linking
parameters and all ranks. The family is constructed from the first layer. -/
theorem of_pointed_quantumLinear (hp : IsPointedCoalgebra k H)
    (hc : ∀ g h : GroupLike k H, g * h = h * g)
    (horder : ∀ p : ℕ, p.Prime → p < 11 → ¬p ∣ Nat.card (GroupLike k H))
    (hq : letI : CommGroup (GroupLike k H) :=
      { (inferInstance : Group (GroupLike k H)) with mul_comm := hc }
      ∀ {m : ℕ} (F : SkewFamily k H (GroupLike k H) (Fin m)),
        F.group = GroupLike.valMonoidHom k H → IsQuantumLinear F.braiding) :
    FiniteGeneration k H := by
  classical
  let := finite_groupLike k H
  let := Fintype.ofFinite (GroupLike k H)
  let : CommGroup (GroupLike k H) :=
    { (inferInstance : Group (GroupLike k H)) with mul_comm := hc }
  obtain ⟨m,F,-,hg,hm,-⟩ := exists_cartan_firstLayer hp hc horder
  exact of_quantumLinear hp hm (fun g h => ⟨⟨g,h⟩, by rw [hg]; rfl⟩) horder (hq F hg)

/-- Reduction of the arbitrary pointed case to a statement solely about
unlinked positive Serre algebras with at least one edge. Diagrams without
edges require no input. -/
theorem of_pointed_of_positivePBW (hp : IsPointedCoalgebra k H)
    (hc : ∀ g h : GroupLike k H, g * h = h * g)
    (horder : ∀ p : ℕ, p.Prime → p < 11 → ¬p ∣ Nat.card (GroupLike k H))
    (hPBW : ∀ {m : ℕ} {Γ : Type u} [CommGroup Γ] [Fintype Γ]
      (D : Datum k Γ (Fin m)) (T : CartanTypeDatum D.braiding),
      (∀ p : ℕ, p.Prime → p < 11 → ¬p ∣ Nat.card Γ) →
      ¬ IsQuantumLinear D.braiding → Nonempty T.PositivePBW) :
    FiniteGeneration k H := by
  apply of_pointed_of_rootPresentations hp hc horder
  intro m A Γ _ _ _ _ _ F T ho
  by_cases h : IsQuantumLinear F.braiding
  · exact F.rootPresentation_of_isQuantumLinear T ho h
  obtain ⟨P⟩ := hPBW F.toDatum T ho h
  obtain ⟨lam,hlam,hS⟩ := T.exists_isRealisation ho
  exact ⟨SkewFamily.rootPresentation P hS⟩

end CatLib.HopfCohomology

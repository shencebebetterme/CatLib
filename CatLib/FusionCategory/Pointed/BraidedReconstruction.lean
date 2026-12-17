/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:09:28 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.BraidingRecovery
public import CatLib.FusionCategory.Pointed.BraidedQuadratic

/-! # Braided reconstruction of a pointed fusion category

Transport a given braiding across the linear tensor equivalence of
EGNO 4.10.3. It forces the label group to be commutative and is then
determined by its scalars on pairs of lines.
-/

@[expose] public section
noncomputable section
namespace CatLib.PointedFusionCategory
open CategoryTheory MonoidalCategory AbelianThreeCocycle
universe u v
variable (k : Type u) [Field k] [IsAlgClosed k] (C : Type v) [Category.{u} C]
  [PointedFusionCategory k C] [BraidedCategory C]

/-- Every pointed braided fusion category comes from an abelian three-cocycle
on a finite abelian group. The equivalence is k-linear and braided. -/
theorem exists_braidedGradedEquivalence :
    ∃ (G : Type u) (_ : CommGroup G) (_ : Finite G) (v : cocycles G kˣ),
      letI := GradedVec.twistedBraiding v.property
      Nonempty (LinearBraidedEquivalence k (Vec v) C) := by
  obtain ⟨G, group, finite, ω, h, E, lin, ⟨m⟩⟩ := exists_twistedGradedEquivalence (C := C) k
  let := m
  let groups := (TwistedGradedVec.gradingGroupEquiv ω h).trans (Units.mapEquiv (Skeleton.mulEquiv E))
  let : CommGroup G := { group with mul_comm := fun x y => groups.injective (by simp [mul_comm]) }
  let B := BraidedCategory.ofFullyFaithful E.functor
  let := B
  let braided : E.functor.Braided := { m with
    braided := fun X Y => by
      let F := E.functor
      change Functor.LaxMonoidal.μ F X Y ≫ F.map (F.preimage (Functor.OplaxMonoidal.δ F X Y ≫
        (β_ (F.obj X) (F.obj Y)).hom ≫ Functor.LaxMonoidal.μ F Y X)) = _
      rw [F.map_preimage, Functor.Monoidal.μ_δ_assoc] }
  obtain ⟨c, hc, hh⟩ := GradedVec.exists_braiding_cocycle h
  let v : cocycles G kˣ := ⟨(ω,c),hc⟩
  refine ⟨G, inferInstance, finite, v, ?_⟩
  let := GradedVec.twistedBraiding hc
  let actual : E.functor.Braided := { m with
    braided := fun X Y => by
      change _ ≫ E.functor.map ((GradedVec.twistedBraiding hc).braiding X Y).hom = _
      rw [← hh]
      exact braided.braided X Y }
  exact ⟨{ equiv := E
           braided := actual
           linear := lin
           additive := Functor.additive_of_preserves_binary_products E.functor }⟩

end CatLib.PointedFusionCategory

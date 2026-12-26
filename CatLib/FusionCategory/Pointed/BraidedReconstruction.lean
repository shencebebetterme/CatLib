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
section Presentation
open GradedVec
variable {k G : Type u} [Field k] [CommGroup G] {C : Type*} [Category* C]
    [MonoidalCategory C] [BraidedCategory C]

/-- A full and faithful monoidal realization induces a scalar braiding on
the given graded model. The label group may be infinite. -/
theorem braidingOfPresentation {ω : G → G → G → kˣ} (h : IsAssociatorCocycle ω)
    (F : TwistedGradedVec ω h ⥤ C) [F.Full] [F.Faithful] [m : F.Monoidal] :
    ∃ (c : G → G → kˣ) (hc : Laws ω c),
      letI := twistedBraiding hc
      Nonempty F.Braided := by
  let B := BraidedCategory.ofFullyFaithful F
  let := B
  let braided : F.Braided := { m with
    braided := fun X Y => by
      change Functor.LaxMonoidal.μ F X Y ≫ F.map (F.preimage (Functor.OplaxMonoidal.δ F X Y ≫
        (β_ (F.obj X) (F.obj Y)).hom ≫ Functor.LaxMonoidal.μ F Y X)) = _
      rw [F.map_preimage, Functor.Monoidal.μ_δ_assoc] }
  obtain ⟨c,hc,hh⟩ := exists_braiding_cocycle h
  refine ⟨c,hc,?_⟩
  let := twistedBraiding hc
  refine ⟨{ m with braided := fun X Y => ?_ }⟩
  change _ ≫ F.map ((twistedBraiding hc).braiding X Y).hom = _
  rw [← hh]
  exact braided.braided X Y

/-- Equal diagonals let us correct the tensorator by a scalar gauge.
The gauge equivalence is the identity on the underlying diagram category. -/
theorem correctPresentation [Preadditive C] [Linear k C] (v w : cocycles G kˣ) :
    letI := twistedBraiding v.property
    letI := twistedBraiding w.property
    ∀ (E : LinearBraidedEquivalence k (Vec w) C), (∀ a, v.val.2 a a = w.val.2 a a) →
      ∃ T : LinearBraidedEquivalence k (Vec v) C,
        T.equiv.functor = E.equiv.functor := by
  let := twistedBraiding v.property
  let := twistedBraiding w.property
  intro E d
  obtain ⟨j,h⟩ := (exists_gauge_iff v w).mpr d
  refine ⟨(gaugeEquivalence v w j h).trans E, ?_⟩
  apply CategoryTheory.Functor.ext (fun _ => rfl)

/-- If the self-crossings in a tensor presentation agree with the prescribed
diagonal, the tensorator can be corrected without changing the underlying functor. -/
theorem exists_braided_of_presentation [Preadditive C] [Linear k C]
    (v : cocycles G kˣ) (E : Vec v ≌ C) [E.functor.Additive] [E.functor.Linear k]
    [E.functor.Monoidal]
    (d : ∀ a, (β_ (E.functor.obj (line k a)) (E.functor.obj (line k a))).hom =
      (v.val.2 a a : k) • 𝟙 (E.functor.obj (line k a) ⊗ E.functor.obj (line k a))) :
    letI := twistedBraiding v.property
    ∃ T : LinearBraidedEquivalence k (Vec v) C,
      T.equiv.functor = E.functor := by
  obtain ⟨c,h,⟨b⟩⟩ := braidingOfPresentation v.property.pentagon E.functor
  let w : cocycles G kˣ := ⟨(v.val.1,c),h⟩
  let := twistedBraiding w.property
  let T : LinearBraidedEquivalence k (Vec w) C := { equiv := E, braided := b }
  have t : ∀ a, v.val.2 a a = w.val.2 a a := fun a =>
    (diagonal_of_image w T.equiv.functor a _ (d a)).symm
  exact correctPresentation v w T t

end Presentation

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
  obtain ⟨c, hc, ⟨b⟩⟩ := braidingOfPresentation h E.functor
  let v : cocycles G kˣ := ⟨(ω,c),hc⟩
  refine ⟨G, inferInstance, finite, v, ?_⟩
  let := GradedVec.twistedBraiding hc
  exact ⟨{ equiv := E
           braided := b
           linear := lin
           additive := Functor.additive_of_preserves_binary_products E.functor }⟩

end CatLib.PointedFusionCategory

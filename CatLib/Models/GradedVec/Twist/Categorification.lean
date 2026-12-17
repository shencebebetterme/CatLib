/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 18:27:29 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.Classification
public import CatLib.TensorCategory.CategorificationClasses
public import CatLib.TensorCategory.GroupRingCategorification
public import CatLib.CategoryTheory.Monoidal.AssociatorOuterAction

/-! # The labelled categorification of ℤ[G] attached to a cocycle

The simple of degree g is the homogeneous line. This works for any group G
because individual graded spaces have finite support. Fixing the group basis
gives equality in H³, while forgetting the labels gives equality of Out(G)
orbits (EGNO 4.10.3–4).
-/

@[expose] public section
noncomputable section
namespace CatLib.TwistedGradedVec
open CategoryTheory MonoidalCategory Categorification GradedVec
universe u
variable {k G : Type u} [Field k] [Group G] {ω η : G → G → G → kˣ}
  (hω : IsAssociatorCocycle ω) (hη : IsAssociatorCocycle η)

local notation "Tw" => TwistedGradedVec ω hω

/-- Only the individual decompositions into simple objects need be finite. -/
instance semisimpleMultitensorCategory : SemisimpleMultitensorCategory k Tw where
  semisimple := GradedVec.semisimple k

/-- The canonical based-ring identification sends the basis vector g to [k_g]. -/
def categorification : Categorification (groupRingBased G) k Tw := by
  let e : G ≃ SimpleClass Tw := simpleClassEquiv k
  let i (g : G) : (e g).rep ≅ (show Tw from line k g) := SimpleClass.repOfIso (line k g)
  apply Categorification.ofGroupRing k e (i 1 ≪≫ lineUnitIso ω hω)
  exact fun g h => (i g ⊗ᵢ i h) ≪≫ GradedVec.lineTensorIso k g h ≪≫ (i (g * h)).symm

/-- The category with its group-ring labels, before quotienting by tensor equivalence. -/
def model : SemisimpleModel.{u+1,u} (groupRingBased G) k where
  C := TwistedGradedVec ω hω
  multitensor := MultitensorCategory.ofExisting k _
  identification := categorification hω

/-- The representative selected by the based-ring marking is a line in the prescribed degree. -/
def modelLineIso (g : G) : (model hω).simple g ≅ (show Tw from line k g) :=
  SimpleClass.repOfIso (line k g)

/-- The basis label, including its degree, is retained in the Grothendieck ring. -/
theorem categorification_basis (g : G) :
    (categorification hω).ringEquiv ((groupRingBased G).basis g) =
      GrothendieckRing.of (show Tw from line k g) :=
  ((categorification hω).on_basis g).trans (GrothendieckRing.of_iso (modelLineIso hω g))

/-- Label-preserving equivalence of the actual categorifications detects the class in H³. -/
theorem model_equivalent_iff :
    (model hω).Equivalent (model hη) ↔ hω.cohomologyClass = hη.cohomologyClass := by
  rw [← equivalent_preserving_lines_iff hω hη]
  constructor
  · rintro ⟨E, lin, mon, e⟩
    exact ⟨E, lin, mon, fun g =>
      ⟨E.functor.mapIso (modelLineIso hω g).symm ≪≫ (e g).some ≪≫ modelLineIso hη g⟩⟩
  · rintro ⟨E, lin, mon, e⟩
    exact ⟨E, lin, mon, fun g =>
      ⟨E.functor.mapIso (modelLineIso hω g) ≪≫ (e g).some ≪≫ (modelLineIso hη g).symm⟩⟩

/-- EGNO 4.10.4. Without the marking the invariant is the Out(G)-orbit. -/
theorem equivalent_iff_outerOrbit :
    (∃ E : TwistedGradedVec ω hω ≌ TwistedGradedVec η hη,
      E.functor.Linear k ∧ Nonempty E.functor.Monoidal) ↔ hω.outerOrbit = hη.outerOrbit := by
  rw [equivalent_iff_groupIso_cohomologyClass, hω.outerOrbit_eq_iff hη]
  exact exists_congr fun f => hω.cohomologyClass_eq_iff (hη.comap f.toMonoidHom)

end CatLib.TwistedGradedVec

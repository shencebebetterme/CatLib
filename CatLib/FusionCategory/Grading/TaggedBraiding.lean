/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:09:30 +08:00
-/
module

public import CatLib.FusionCategory.Grading.TaggedCentralTranslations
public import CatLib.FusionCategory.Grading.CentralExtension

/-! # A braided marking from homogeneous central translations

A braided functor to the center of the tagged objects, fully faithful
after forgetting the half-braidings, extends the given braiding to a
central inclusion on the sum completion.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory MonoidalCategory Functor.LaxMonoidal
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000
universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [Group G]
    {C : Type (u+1)} [Category.{u} C] [FusionCategory k C] [Fintype (SimpleClass C)]
    (γ : FusionGrading k C G)
    {B : Type*} [Category* B] [MonoidalCategory B] [BraidedCategory B] [Preadditive B] [Linear k B]
    (T : B ⥤ Center γ.Homogeneous) [T.Braided]
local notation "J" => γ.homogeneousInclusion
local notation "V" => T ⋙ Center.forget γ.Homogeneous ⋙ γ.homogeneousInclusion
local notation "P" => γ.component k C 1

section

/-- Mark the neutral component by a fully faithful braided tensor functor
with precisely the prescribed image. -/
def neutralEquivalence [BraidedCategory (γ.Component 1)]
    (U₀ : B ⥤ C) [U₀.Monoidal] [U₀.Full] [U₀.Faithful] [U₀.Additive] [U₀.Linear k]
    (image : ∀ X, U₀.essImage X ↔ (P) X)
    (br : ∀ X Y (p : (P) (U₀.obj X)) (q : (P) (U₀.obj Y)),
      μ U₀ X Y ≫ U₀.map (β_ X Y).hom =
      (β_ (show γ.Component 1 from ⟨_,p⟩) (show γ.Component 1 from ⟨_,q⟩)).hom.hom ≫ μ U₀ Y X) :
    LinearBraidedEquivalence k B (γ.Component 1) := by
  let q (X : B) := (image _).mp (show U₀.essImage (U₀.obj X) from ⟨X,⟨Iso.refl _⟩⟩)
  let U := (P).lift U₀ q
  let : U.IsEquivalence := by
    refine { full := by unfold U; infer_instance
             faithful := by unfold U; infer_instance
             essSurj := ⟨fun Y => ?_⟩ }
    obtain ⟨X,⟨e⟩⟩ := (image _).mpr Y.property
    exact ⟨X,⟨(P).isoMk e⟩⟩
  let braid : U.Braided := {
    toMonoidal := monoidalLift (P) U₀ q
    braided X Y := (P).hom_ext (br X Y (q X) (q Y)) }
  exact {
    equiv := U.asEquivalence
    braided := braid
    additive := ⟨(P).hom_ext U₀.map_add⟩
    linear := ⟨fun f r => (P).hom_ext (U₀.map_smul r f)⟩ }

end

omit [Preadditive B] [Linear k B] in
/-- Keep the chosen central family on all tagged test objects. -/
theorem compatible_neutralCrossing [(V).Full]
    (image : ∀ X, (V).essImage X ↔ (P) X) :
    ∃ b : γ.NeutralCrossing, ∀ i (q : (P) ((V).obj i)) (Y : γ.Homogeneous),
      ((b.half ⟨_,q⟩).β ((J).obj Y)).hom = (J).map (((T.obj i).2.β Y).hom) := by
  have full : FullTensorFamily (Center.forget γ.Homogeneous) T.obj := by
    constructor
    · intro X Y f
      obtain ⟨r,e⟩ := (V).map_surjective (X := X) (Y := Y) ((J).map f)
      exact ⟨T.map r,(J).map_injective e⟩
    · exact fun X Y => ⟨X ⊗ Y,⟨Functor.Monoidal.μIso T X Y⟩⟩
  have cover (W : γ.Component 1) : ∃ X, Nonempty ((T.obj X).1 ≅ γ.neutralTags.obj W) := by
    obtain ⟨X,⟨e⟩⟩ := (image _).mpr W.property
    exact ⟨X,⟨(J).preimageIso e⟩⟩
  exact γ.neutralCrossing_compatible full cover

/-- The prescribed neutral braiding is realized by the completed central inclusion. -/
theorem marked_neutralCrossing [(V).Full] [(V).Faithful] [(V).Additive] [(V).Linear k]
    (image : ∀ X, (V).essImage X ↔ (P) X) :
    ∃ b : γ.NeutralCrossing, letI := b.central.braided
      Nonempty (LinearBraidedEquivalence k B (γ.Component 1)) := by
  obtain ⟨b,good⟩ := γ.compatible_neutralCrossing T image
  refine ⟨b,?_⟩
  let := b.central.braided
  refine ⟨γ.neutralEquivalence (V) image ?_⟩
  intro X Y p q
  change μ (V) X Y ≫ (V).map (β_ X Y).hom =
    ((b.half ⟨_,p⟩).β ((V).obj Y)).hom ≫ μ (V) Y X
  erw [good X p (T.obj Y).1]
  have e := congrArg ((Center.forget γ.Homogeneous ⋙ (J)).map)
    (Functor.LaxBraided.braided (F := T) X Y)
  rw [Functor.map_comp,Functor.map_comp] at e
  have u (A B : Center γ.Homogeneous) :
      μ (Center.forget γ.Homogeneous ⋙ (J)) A B =
        𝟙 ((J).obj A.1 ⊗ (J).obj B.1) := Category.id_comp _
  erw [comp_μ,comp_μ T _ Y X,u,u,Category.id_comp,Category.id_comp]
  exact e

end CatLib.FusionGrading

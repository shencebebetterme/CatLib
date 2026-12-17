/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 01:13:02 +08:00
-/
module

public import CatLib.FusionCategory.Grading.Realization
public import CatLib.CategoryTheory.Monoidal.LaxTensorLift

/-! # Identifying the neutral component after additive completion

Given a fully faithful `J : B ⥤ H` whose essential image is the fiber
`H₁`, passage to finite sums identifies `B` with `Total₁`. Every neutral
matrix is isomorphic to a singleton of degree one. The inclusions into
`Total` agree as tensor functors when `J` is strong monoidal.
-/

@[expose] public section
noncomputable section
namespace CatLib.HomogeneousSystem
open CategoryTheory MonoidalCategory Functor.LaxMonoidal
set_option backward.isDefEq.respectTransparency false

universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [Group G] [Finite G]
  {H : Type (u+1)} [Category.{u} H] [Preadditive H] [Linear k H]
  [MonoidalCategory H] [MonoidalPreadditive H] [MonoidalLinear k H]
  {B : Type*} [Category* B] (S : HomogeneousSystem k G H)
  (J : B ⥤ H) (ff : J.FullyFaithful) (neutral : ∀ X, S.degree (J.obj X) = 1)
  (exhaustive : ∀ X, S.degree X = 1 → J.essImage X)

/-- Corestrict the composite `B ⥤ H ⥤ Total` to its neutral component. -/
def neutralLift : B ⥤ S.grading.Component 1 :=
  (S.grading.component k S.Total 1).lift (J ⋙ S.inclusion) fun X => by
    change S.grading.component k S.Total 1 (S.inclusion.obj (J.obj X))
    exact (congrArg (fun t => S.grading.component k S.Total t (S.inclusion.obj (J.obj X)))
      (neutral X)).mp (S.component (J.obj X))

/-- Full faithfulness of the neutral marking survives passage to singleton matrices. -/
def neutralLiftFullyFaithful : (S.neutralLift J neutral).FullyFaithful := by
  let := ff.full
  let := ff.faithful
  unfold neutralLift
  exact Functor.FullyFaithful.ofFullyFaithful _

/-- Exhausting the degree-one fiber in `H` is equivalent to essential surjectivity onto `Total₁`. -/
theorem neutralLift_essSurj_iff :
    (S.neutralLift J neutral).EssSurj ↔ ∀ X, S.degree X = 1 → J.essImage X := by
  constructor
  · intro surj X hX
    let Y : S.grading.Component 1 := ⟨S.inclusion.obj X, by
      simpa only [hX] using S.component X⟩
    obtain ⟨V,⟨e⟩⟩ := surj.mem_essImage Y
    exact ⟨V,⟨S.inclusion.preimageIso ((S.grading.component k S.Total 1).ι.mapIso e)⟩⟩
  · intro h
    constructor
    intro Y
    obtain ⟨X,hX,⟨e⟩⟩ := S.exists_singleton 1 Y.property
    obtain ⟨V,⟨b⟩⟩ := h X hX
    exact ⟨V,⟨ObjectProperty.isoMk _ (S.inclusion.mapIso b ≪≫ e)⟩⟩

/-- A fully faithful functor identifying `B` with `H₁` gives `B ≌ Total₁`
by the original functor followed by singleton inclusion. -/
def neutralEquivalence : B ≌ S.grading.Component 1 := by
  let p := S.neutralLiftFullyFaithful J ff neutral
  let : (S.neutralLift J neutral).IsEquivalence :=
    { full := p.full
      faithful := p.faithful
      essSurj := (S.neutralLift_essSurj_iff J neutral).mpr exhaustive }
  exact (S.neutralLift J neutral).asEquivalence

@[simp] theorem neutralEquivalence_obj (X : B) :
    ((S.neutralEquivalence J ff neutral exhaustive).functor.obj X).obj =
      S.inclusion.obj (J.obj X) := rfl

@[simp] theorem neutralEquivalence_map {X Y : B} (f : X ⟶ Y) :
    ((S.neutralEquivalence J ff neutral exhaustive).functor.map f).hom =
      S.inclusion.map (J.map f) := rfl

instance [Preadditive B] [J.Additive] :
    (S.neutralEquivalence J ff neutral exhaustive).functor.Additive :=
  ⟨fun {_ _ _ _} => ObjectProperty.hom_ext _ (J ⋙ S.inclusion).map_add⟩

instance [Preadditive B] [Linear k B] [J.Additive] [J.Linear k] :
    (S.neutralEquivalence J ff neutral exhaustive).functor.Linear k :=
  ⟨fun f c => ObjectProperty.hom_ext _ ((J ⋙ S.inclusion).map_smul c f)⟩

/-- Including the marked neutral component in `Total` gives the specified
singleton-valued functor `J ⋙ S.inclusion` on objects and maps. -/
def neutralEquivalenceInclusion :
    (S.neutralEquivalence J ff neutral exhaustive).functor ⋙ (S.grading.component k S.Total 1).ι ≅
      J ⋙ S.inclusion :=
  Iso.refl _

variable [MonoidalCategory B] [J.Monoidal]

instance : (S.neutralEquivalence J ff neutral exhaustive).functor.Monoidal :=
  monoidalLift (S.grading.component k S.Total 1) (J ⋙ S.inclusion)
    (fun X => (S.neutralLift J neutral).obj X |>.property)

instance : (S.neutralEquivalenceInclusion J ff neutral exhaustive).hom.IsMonoidal where
  unit := by
    change (𝟙 _ ≫ ε (J ⋙ S.inclusion)) ≫ 𝟙 _ = _
    simp
  tensor X Y := by
    change (𝟙 _ ≫ μ (J ⋙ S.inclusion) X Y) ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ μ (J ⋙ S.inclusion) X Y
    simp

end CatLib.HomogeneousSystem

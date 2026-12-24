/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 17:44:18 +08:00
-/
module

public import CatLib.FusionCategory.Grading.RelativeComparison
public import CatLib.FusionCategory.Grading.RepresentationFunctor
public import CatLib.TensorCategory.Equivariantization.RepKernel

/-!
# The representation subcategory under relative restriction

Equation (27) and Remark 3.6 of Gelaki–Naidu–Nikshych. Restriction
takes the grading representation to the ordinary equivariant copower
of the unit. The equivariance on its columns recovers the action on
the vector space, including the inverse in the half-braiding convention.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory MonoidalCategory Limits EquivariantObject.RegularRep CategoricalGroupAction
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] Abelian.hasFiniteBiproducts relativeFusion
universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [Group G] {C : Type*} [Category.{u} C]
    [FusionCategory k C] [Fintype (SimpleClass C)] (γ : FusionGrading k C G)
    [CharZero k]
local notation "P" => γ.component k C 1
local notation "R" => RelativeCenter (ObjectProperty.ι (γ.component k C 1))
local notation "J" => RelativeCenter.restrict (ObjectProperty.ι (γ.component k C 1))
local notation "U" => RelativeCenter.forget (ObjectProperty.ι (γ.component k C 1))
local notation "ι" V => FiniteCopower.ι k V (𝟙_ C)
local notation "j" V => FiniteCopower.ι k V (𝟙_ R)
variable (V : FDRep k G)

/-- Each vector gives a relative central map because degree one acts trivially. -/
def relativeColumn : V →ₗ[k] ((J).obj (𝟙_ (Center C)) ⟶ (J).obj (γ.representationObject V)) where
  toFun v := {
    f := (ι V) v
    comm X := by
      change (ι V) v ▷ X.obj ≫ (γ.representationExchange V).hom.app X.obj =
        ((λ_ X.obj).hom ≫ (ρ_ X.obj).inv) ≫ X.obj ◁ (ι V) v
      rw [γ.representationExchange_homogeneous V X.property, column_degreeCrossing]
      simp }
  map_add' x y := RelativeCenter.Hom.ext (map_add (ι V) x y)
  map_smul' c x := RelativeCenter.Hom.ext (map_smul (ι V) c x)

/-- The restriction is a copower of the relative central unit. -/
def relativeCopower : FiniteCopower.obj k V (𝟙_ R) ≅ (J).obj (γ.representationObject V) := by
  let e := FiniteCopower.mapIso k V (𝟙_ R) (U) (Y := 𝟙_ C) (Iso.refl _) (LinearEquiv.refl k V)
  have t : e.hom = (U).map (FiniteCopower.desc k (γ.relativeColumn V)) := by
    apply FiniteCopower.map_hom_ext k V (𝟙_ R) (U)
    intro v
    erw [FiniteCopower.map_ι_mapIso_hom, ← Functor.map_comp, FiniteCopower.ι_desc,
      Iso.refl_hom, Category.id_comp]
    rfl
  apply RelativeCenter.isoMk e
  intro X
  rw [t]
  exact (FiniteCopower.desc k (γ.relativeColumn V)).comm X

omit [CharZero k] in
@[reassoc] theorem ι_relativeCopower (v : V) :
    (j V) v ≫ (γ.relativeCopower V).hom = γ.relativeColumn V v := by
  apply (U).map_injective
  rw [Functor.map_comp]
  erw [FiniteCopower.map_ι_mapIso_hom, Iso.refl_hom, Category.id_comp]
  rfl

omit [CharZero k] in
theorem translate_column (hf : γ.IsFaithful) (g : G) (v : V) :
    γ.translatedCoefficient hf g (γ.relativeColumn V v) = γ.relativeColumn V (V.ρ g v) := by
  apply γ.translatedCoefficient_eq
  intro X hx
  change (ι V) (V.ρ g v) ▷ X ≫ (γ.representationExchange V).hom.app X =
    ((λ_ X).hom ≫ (ρ_ X).inv) ≫ X ◁ (ι V) v
  rw [γ.representationExchange_homogeneous V hx, column_degreeCrossing]
  simp


namespace RelativeTranslation
variable {γ} {hf : γ.IsFaithful} [CategoricalGroupAction G (RelativeCenter (γ.component k C 1).ι)]
    (s : γ.RelativeTranslation hf)
local notation "E" => EquivariantObject G R

/-- Under the comparison of Theorem 3.5 the grading representation is the
standard equivariant copower with the given action on its coordinates. -/
def representationIso :
    letI := s.tensorAction
    object R V ≅ s.comparison.obj (γ.representationObject V) := by
  letI := s.tensorAction
  apply EquivariantObject.isoMk (γ.relativeCopower V)
  intro g
  apply FiniteCopower.map_hom_ext k V (𝟙_ R) (act R g)
  intro v
  change (act R g).map ((j V) v) ≫ (actionIso R V g).hom ≫ (γ.relativeCopower V).hom =
    (act R g).map ((j V) v) ≫ (act R g).map (γ.relativeCopower V).hom ≫
      (s.u g (γ.representationObject V)).hom
  erw [action_ι_assoc, ι_relativeCopower, ← Functor.map_comp_assoc, ι_relativeCopower,
    s.move, translate_column]
  rfl

/-- The comparison is natural in all intertwining maps. -/
def representationComparison :
    letI := s.tensorAction
    functor k G R ⋙ Center.forget E ≅ γ.representationFunctor ⋙ s.comparison := by
  letI := s.tensorAction
  refine NatIso.ofComponents (fun W => s.representationIso W) ?_
  intro X Y f
  apply EquivariantObject.Hom.ext
  apply FiniteCopower.hom_ext k
  intro v
  change (j X) v ≫ onMap R f ≫ (γ.relativeCopower Y).hom =
    (j X) v ≫ (γ.relativeCopower X).hom ≫ (J).map (γ.representationMap f)
  erw [ι_onMap_assoc, ι_relativeCopower, ι_relativeCopower_assoc]
  exact RelativeCenter.Hom.ext (ι_onMap C f v).symm

end RelativeTranslation

/-- Remark 3.6. The essential image of `Rep(G)` consists exactly of those
central objects that become sums of copies of the unit after restriction. -/
theorem representation_essImage_iff (hf : γ.IsFaithful) (Z : Center C) :
    γ.representationFunctor.essImage Z ↔ IsSumOfTensorUnits ((J).obj Z) := by
  let := γ.relativeAction hf
  let s := γ.relativeTranslation hf
  let := s.tensorAction
  erw [← (frame k G R).essImage_iff (s.comparison.obj Z)]
  constructor
  · rintro ⟨W,⟨e⟩⟩
    exact ⟨W,⟨s.representationIso W ≪≫ s.comparison.mapIso e⟩⟩
  · rintro ⟨W,⟨e⟩⟩
    exact ⟨W,⟨s.fullyFaithful.preimageIso ((s.representationIso W).symm ≪≫ e)⟩⟩

end CatLib.FusionGrading

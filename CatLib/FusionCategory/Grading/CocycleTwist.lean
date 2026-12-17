/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 01:14:58 +08:00
-/
module

public import CatLib.FusionCategory.Grading.ScalarEquivalence

/-! # Cocycle twists of arbitrary faithfully graded fusion categories

For `X,Y,Z` in degrees `g,h,l`, the new associator is
`ω g h l • (α_ X Y Z).hom`. The additive envelope extends it to mixed
objects. Cohomologous cocycles induce graded linear tensor equivalences.
See EGNO, *Tensor Categories*, §2.6 and ENO, *Fusion categories and
homotopy theory*, §§6–8.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [Group G] {C : Type (u+1)}
    [Category.{u} C] [FusionCategory k C] [Fintype (SimpleClass C)]
    (γ : FusionGrading k C G) (hf : γ.IsFaithful)

instance : γ.neutralTags.Additive where map_add := rfl
instance : γ.neutralTags.Linear k where map_smul _ _ := rfl

/-- The neutral objects are tagged by `1`. All maps between them remain available. -/
def neutralTagsFullyFaithful : γ.neutralTags.FullyFaithful where
  preimage f := ObjectProperty.homMk f.hom
  map_preimage _ := rfl
  preimage_map _ := rfl

/-- Tensoring the tagged unit on the left gives the identity up to the unitor. -/
def homogeneousUnitLeft :
    γ.homogeneousReassociation.tensorLeft (𝟙_ γ.Homogeneous) ≅ 𝟭 γ.Homogeneous :=
  NatIso.ofComponents (fun X => λ_ X) fun f => by
    change (𝟙 (𝟙_ γ.Homogeneous) ⊗ₘ f) ≫ (λ_ _).hom = (λ_ _).hom ≫ f
    rw [id_tensorHom, leftUnitor_naturality]

/-- Tensoring the tagged unit on the right gives the identity up to the unitor. -/
def homogeneousUnitRight :
    γ.homogeneousReassociation.tensorRight (𝟙_ γ.Homogeneous) ≅ 𝟭 γ.Homogeneous :=
  NatIso.ofComponents (fun X => ρ_ X) fun f => by
    change (f ⊗ₘ 𝟙 (𝟙_ γ.Homogeneous)) ≫ (ρ_ _).hom = (ρ_ _).hom ≫ f
    rw [tensorHom_id, rightUnitor_naturality]

attribute [local instance] neutralFusionCategory

/-- The homogeneous data for a scalar twist. The chosen unit is cancellable
because tensoring with it is naturally isomorphic to the identity. -/
def twistData : (γ.homogeneousGrading hf).ExtensionData (γ.Component 1) where
  models := γ.taggedModel
  base := γ.neutralTags
  ff := γ.neutralTagsFullyFaithful
  neutral _ := rfl
  exhaustive := by
    rintro ⟨g,X,h⟩ e
    change g = 1 at e
    subst g
    exact ⟨⟨X,h⟩,⟨Iso.refl _⟩⟩
  μ := Functor.Monoidal.μIso γ.neutralTags
  natural := Functor.LaxMonoidal.μ_natural γ.neutralTags
  associativity X Y Z := by
    have h := Functor.LaxMonoidal.associativity γ.neutralTags X Y Z
    rw [← tensorHom_id, ← id_tensorHom] at h
    exact h
  cancelLeft := (Functor.FullyFaithful.id _).ofIso γ.homogeneousUnitLeft.symm
  cancelRight := (Functor.FullyFaithful.id _).ofIso γ.homogeneousUnitRight.symm
  cover := γ.taggedCover hf

variable {ω η : G → G → G → kˣ}

/-- The cocycle equation is exactly the pentagon for the new associator. -/
def correction (h : IsAssociatorCocycle ω) : (γ.homogeneousGrading hf).Correction :=
  ⟨ω,(γ.pentagon_rescale_iff hf ω).mpr h⟩

/-- The homogeneous category with its twisted associator and unit constraints. -/
abbrev twistSystem (h : IsAssociatorCocycle ω) :=
  (γ.twistData hf).system (γ.correction hf h)

/-- On actual homogeneous objects the associator is multiplied by the value of `ω`. -/
theorem twist_associator (h : IsAssociatorCocycle ω) (X Y Z : γ.Homogeneous) :
    let T := (γ.twistData hf).Corrected (γ.correction hf h)
    (α_ (show T from X) (show T from Y) (show T from Z)).hom =
      ω X.degree Y.degree Z.degree • (α_ X Y Z).hom := rfl

variable [Finite G]

/-- A faithful grading on the fusion category twisted by `ω`. -/
abbrev twist (h : IsAssociatorCocycle ω) := (γ.twistSystem hf h).grading

theorem twist_faithful (h : IsAssociatorCocycle ω) : (γ.twist hf h).IsFaithful :=
  (γ.twistSystem hf h).faithful

/-- Cohomologous twists are equivalent as graded fusion categories. The
tensorator on homogeneous objects uses a two-cochain witnessing the equality. -/
def twistEquivalence (h : IsAssociatorCocycle ω) (h' : IsAssociatorCocycle η)
    (e : h.cohomologyClass = h'.cohomologyClass) :
    (γ.twist hf h).GradedEquivalence (γ.twist hf h') := by
  let t := (h.cohomologyClass_eq_iff h').mp e
  let D := γ.homogeneousGrading hf
  exact ((γ.twistData hf).scalarEquivalence (γ.correction hf h) (γ.correction hf h')
    t.choose ((D.intertwines_iff ω η t.choose).mpr t.choose_spec)).extend

end CatLib.FusionGrading

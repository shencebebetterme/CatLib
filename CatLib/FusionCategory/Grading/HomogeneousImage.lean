/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 11:53:44 +08:00
-/
module

public import CatLib.FusionCategory.Grading.LiftDegreeProjectors
public import CatLib.FusionCategory.Grading.LiftKernel
import CatLib.FusionCategory.Dimension.Dominant

/-!
# Homogeneous images and the adjoint subcategory

An additive tensor functor lifts all projections of a grading precisely when
it sends the adjoint subcategory into the neutral component. Testing the universal
grading suffices for all gradings. The proof works for noncommutative grading groups
and does not require the functor to be dominant.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory MonoidalCategory Limits FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable {k G C D : Type*} [Field k] [IsAlgClosed k] [Group G]
    [Category* C] [FusionCategory k C] [Fintype (SimpleClass C)]
    [Category* D] [FusionCategory k D] [Fintype (SimpleClass D)]
    (γ : FusionGrading k C G)

/-- The degree of a tensor product with a right dual determines the degree of
the first factor from any simple constituent of the second. -/
theorem component_of_tensor_rightDual {g : G} {X Y : C} {i : SimpleClass C}
    (h : γ.component k C g (X ⊗ Yᘁ)) (hi : ∃ f : i.rep ⟶ Y, f ≠ 0) :
    γ.component k C (g * γ.degree i) X := by
  obtain ⟨f,hf⟩ := hi
  let E := tensorLeftHomLinearEquiv k i.rep Y (Yᘁ : C) (𝟙_ C)
  let p := E.symm (f ≫ (ρ_ Y).inv)
  have np : p ≠ 0 := by
    intro hp
    have t := congrArg E hp
    simp [p] at t
    exact hf t
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
  let : Epi p := epi_of_nonzero_to_simple np
  let := (tensorLeftAdjunction (ᘁX : C) X).isLeftAdjoint
  let : Epi (X ◁ p) := (tensorLeft X).map_epi p
  exact (γ.component k C _).prop_of_epi
    ((α_ X (Yᘁ : C) i.rep).hom ≫ X ◁ p ≫ (ρ_ X).hom)
    (γ.tensor_support h ((γ.component_simple_rep _ i).mpr rfl))

/-- An object is homogeneous exactly when its tensor product with its
right dual is neutral. The zero object satisfies both conditions. -/
theorem exists_component_iff_neutral_tensor_rightDual (X : C) :
    (∃ g, γ.component k C g X) ↔ γ.component k C 1 (X ⊗ Xᘁ) := by
  constructor
  · rintro ⟨g,h⟩
    simpa using γ.tensor_support h (γ.rightDual_support h)
  · intro h
    by_cases occ : ∃ i : SimpleClass C, ∃ f : i.rep ⟶ X, f ≠ 0
    · obtain ⟨i,hi⟩ := occ
      exact ⟨_,γ.component_of_tensor_rightDual h hi⟩
    · exact ⟨1,fun i hi => (occ ⟨i,hi⟩).elim⟩

variable (F : D ⥤ C) [F.Additive] [F.Monoidal]

/-- The obstruction to lifting degree projections is already visible on
the adjoint subcategory of the source. -/
theorem liftsDegrees_iff_adjoint :
    γ.LiftsDegrees F ↔ ∀ X : D, adjointSubcategory ⊤ X → γ.component k C 1 (F.obj X) := by
  let := faithful_of_fusionTensorFunctor k F
  constructor
  · exact fun l X h => (l.component 1 X).mp (l.grading.adjoint_le_neutral k D X h)
  · intro h
    apply (γ.liftsDegrees_iff_homogeneous
      (fun X => IsMultifusionCategory.semisimple (k := k) X) F).mpr
    intro i
    rw [γ.exists_component_iff_neutral_tensor_rightDual]
    let Y := i.rep
    let r : F.obj (Yᘁ : D) ≅ (F.obj Y)ᘁ :=
      rightDualIso (mapExactPairing F Y (Yᘁ : D)) HasRightDual.exact
    let e : F.obj (Y ⊗ Yᘁ) ≅ F.obj Y ⊗ (F.obj Y)ᘁ :=
      (Functor.Monoidal.μIso F Y (Yᘁ : D)).symm ≪≫ whiskerLeftIso (F.obj Y) r
    exact (γ.component k C 1).prop_of_iso e
      (h _ (fun _ _ _ gen => gen _ ⟨i.rep,trivial,inferInstance,⟨Iso.refl _⟩⟩))

variable (k) in
/-- Lifting the universal grading detects preservation of adjoint subcategories. -/
theorem liftsUniversal_iff_adjoint :
    (fusionUniversalGrading k C).LiftsDegrees F ↔
      ∀ X : D, adjointSubcategory ⊤ X → adjointSubcategory ⊤ (F.obj X) := by
  rw [liftsDegrees_iff_adjoint,fusionUniversalGrading_neutral k C]

/-- A lift of the universal grading produces a lift of every grading. -/
theorem lifts_of_liftsUniversal (h : (fusionUniversalGrading k C).LiftsDegrees F) :
    γ.LiftsDegrees F :=
  (γ.liftsDegrees_iff_adjoint F).mpr fun X hx =>
    γ.adjoint_le_neutral k C _ ((liftsUniversal_iff_adjoint k F).mp h X hx)

namespace LiftsDegrees

local notation "B" => fusionPositiveBasis (C := D) k
local notation "U" => fusionUniversalGradingGroup k D
local notation "u" => fusionUniversalGrading k D
variable {γ F} [F.Faithful] (l : γ.LiftsDegrees F)

/-- The homomorphism defined by the lifted grading computes the degree
of the image of any homogeneous object. -/
theorem map_component (g : U) (X : D) (h : (u).component k D g X) :
    γ.component k C (l.grading.lift (B) g) (F.obj X) :=
  (l.component _ X).mp (l.grading.component_lift g X h)

/-- Injectivity of the group homomorphism is detected by the preimage of the
neutral component. Applied to the universal target grading, this says that
the functor reflects the adjoint subcategory. -/
theorem map_injective_iff :
    Function.Injective (l.grading.lift (B)) ↔
      ∀ X : D, γ.component k C 1 (F.obj X) ↔ adjointSubcategory ⊤ X := by
  rw [l.grading.lift_injective_iff,funext_iff]
  simp only [eq_iff_iff,l.component]

/-- The degree homomorphism is onto as soon as the functor is dominant
and the target grading is faithful. -/
theorem map_surjective (dom : IsDominant F) (hf : γ.IsFaithful) :
    Function.Surjective (l.grading.lift (B)) :=
  l.grading.lift_surjective (B) (l.faithful dom hf)

variable {E : Type*} [Category* E] [FusionCategory k E] [Fintype (SimpleClass E)]
    {T : E ⥤ D} [T.Faithful] [T.Additive] [T.Monoidal]

include l in
omit [F.Faithful] [T.Faithful] in
/-- A functor preserving the adjoint subcategory pulls back any already
lifted grading. -/
theorem comp (m : (u).LiftsDegrees T) : γ.LiftsDegrees (T ⋙ F) := by
  apply (γ.liftsDegrees_iff_adjoint _).mpr
  intro X h
  exact (γ.liftsDegrees_iff_adjoint F).mp l _
    ((liftsUniversal_iff_adjoint k T).mp m X h)

/-- Functoriality of the homomorphisms on universal grading groups. -/
theorem map_comp (m : (u).LiftsDegrees T) :
    (l.comp m).grading.lift _ = (l.grading.lift (B)).comp (m.grading.lift _) := by
  symm
  apply (l.comp m).grading.lift_unique
  intro i
  rw [MonoidHom.comp_apply, m.grading.lift_degree]
  exact ((l.comp m).homogeneous i.rep).unique (l.map_component _ _ (m.rep i))
    ((l.comp m).rep i)

end LiftsDegrees

end CatLib.FusionGrading

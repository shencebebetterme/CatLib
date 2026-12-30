/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 13:18:38 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.FullSubcategoryEquivalence
public import CatLib.FusionCategory.Grading.CompositionBasis
public import CatLib.FusionCategory.Grading.Coarsening
public import CatLib.FusionCategory.Grading.PulledComponents
public import CatLib.FusionCategory.Grothendieck.RuleGradings

/-! # Transporting fusion gradings and their homogeneous subcategories

Rules alone transport gradings. An equivalence preserving the simple
degrees identifies each pair of components, including the monoidal
structure at the identity. A tensor equivalence always preserves the
degrees of the transported grading. No relation between the ground
fields or finiteness of the grading group is required.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {k l G : Type*} [Field k] [IsAlgClosed k] [Field l] [IsAlgClosed l] [Group G]
    {C D : Type*} [Category* C] [Category* D]
    [FusionCategory k C] [Fintype (SimpleClass C)] [FusionCategory l D] [Fintype (SimpleClass D)]

namespace PreservesFusionRules

variable {e : SimpleClass C ≃ SimpleClass D} (h : PreservesFusionRules k l e)

/-- Transport a fusion grading along a bijection of the based rings. -/
def fusionGradings (G : Type*) [Group G] :
    FusionGrading k C G ≃ FusionGrading l D G :=
  (fusionSemisimpleGradings k C G).trans
    ((gradingCongr h G).trans (fusionSemisimpleGradings l D G).symm)

theorem fusionGradings_degree (γ : FusionGrading k C G) (i : SimpleClass C) :
    (fusionGradings h G γ).degree (e i) = γ.degree i :=
  congrArg γ.degree (e.symm_apply_apply i)

theorem fusionGradings_eq_iff (γ : FusionGrading k C G) (δ : FusionGrading l D G) :
    fusionGradings h G γ = δ ↔ ∀ i, δ.degree (e i) = γ.degree i := by
  constructor
  · rintro rfl
    exact fusionGradings_degree h γ
  · intro same
    have eq : (fusionGradings h G γ).degree = δ.degree := by
      ext j
      obtain ⟨i,rfl⟩ := e.surjective j
      exact (fusionGradings_degree h γ i).trans (same i).symm
    generalize fusionGradings h G γ = v at *
    cases δ
    cases v
    cases eq
    rfl

theorem fusionGradings_faithful_iff (γ : FusionGrading k C G) :
    (fusionGradings h G γ).IsFaithful ↔ γ.IsFaithful :=
  ⟨fun p g => let ⟨j,hj⟩ := p g; ⟨e.symm j,hj⟩, fun p => p.comp e.symm.surjective⟩

theorem fusionGradings_coarsen {H : Type*} [Group H] (γ : FusionGrading k C G)
    (p : G →* H) :
    fusionGradings h H (γ.coarsen p) = (fusionGradings h G γ).coarsen p := rfl

end PreservesFusionRules

namespace FusionGrading

variable (γ : FusionGrading k C G) (δ : FusionGrading l D G) (e : C ≌ D)
    (same : ∀ i, δ.degree (SimpleClass.equivOfEquivalence e i) = γ.degree i)

theorem graded_iff_degrees :
    (∀ i, δ.component l D (γ.degree i) (e.functor.obj i.rep)) ↔
      ∀ i, δ.degree (SimpleClass.equivOfEquivalence e i) = γ.degree i := by
  constructor
  · intro m i
    exact (δ.component_simple_rep _ _).mp
      ((δ.component l D _).prop_of_iso (SimpleClass.mapRepIso e.functor i).symm (m i))
  · intro h i
    rw [← h i]
    exact δ.component_obj_of_label e.functor (SimpleClass.equivOfEquivalence e)
      (fun j => (SimpleClass.mapRepIso e.functor j).symm) i

include same in
theorem component_inverseImage (g : G) :
    (δ.component l D g).inverseImage e.functor = γ.component k C g := by
  let := e.functor.additive_of_preserves_binary_products
  exact funext fun X => propext (δ.component_iff_map γ e.functor
    ((γ.graded_iff_degrees δ e).mpr same) g X).symm

/-- Restrict the given equivalence to each pair of homogeneous components. -/
def componentCongr (g : G) : γ.Component g ≌ δ.Component g :=
  e.congrFullSubcategory (γ.component_inverseImage δ e same g)

@[simp] theorem componentCongr_obj (g : G) (X : γ.Component g) :
    ((γ.componentCongr δ e same g).functor.obj X).obj = e.functor.obj X.obj := rfl

instance componentCongr_additive (g : G) :
    (γ.componentCongr δ e same g).functor.Additive := by
  let := e.functor.additive_of_preserves_binary_products
  exact e.congrFullSubcategory_additive (γ.component_inverseImage δ e same g)

instance componentCongr_linear {R : Type*} [Semiring R] [Linear R C] [Linear R D]
    [e.functor.Linear R] (g : G) : (γ.componentCongr δ e same g).functor.Linear R :=
  e.congrFullSubcategory_linear (γ.component_inverseImage δ e same g)

instance componentCongr_monoidal [e.functor.Monoidal] :
    (γ.componentCongr δ e same 1).functor.Monoidal :=
  e.congrFullSubcategory_monoidal (γ.component_inverseImage δ e same 1)

instance componentCongr_braided [BraidedCategory C] [BraidedCategory D] [e.functor.Braided] :
    (γ.componentCongr δ e same 1).functor.Braided :=
  e.congrFullSubcategory_braided (γ.component_inverseImage δ e same 1)

/-- The component equivalence commutes with the inclusions. -/
def componentCongrIso (g : G) :
    (γ.componentCongr δ e same g).functor ⋙ (δ.component l D g).ι ≅
      (γ.component k C g).ι ⋙ e.functor :=
  e.congrFullSubcategoryIso (γ.component_inverseImage δ e same g)

instance componentCongrIso_monoidal [e.functor.Monoidal] :
    (γ.componentCongrIso δ e same 1).hom.IsMonoidal :=
  e.congrFullSubcategoryIso_monoidal (γ.component_inverseImage δ e same 1)

section
variable (l) (F : C ⥤ D) [F.Monoidal] [F.IsEquivalence]

/-- The canonical transported grading of the target category. -/
def transport : FusionGrading l D G :=
  PreservesFusionRules.fusionGradings (PreservesFusionRules.of_tensor_equivalence k l F) G γ

theorem transport_degree (i : SimpleClass C) :
    (γ.transport l F).degree (SimpleClass.equivOfEquivalence F.asEquivalence i) =
      γ.degree i :=
  PreservesFusionRules.fusionGradings_degree (PreservesFusionRules.of_tensor_equivalence k l F) γ i

variable {l}

theorem transport_eq_iff :
    γ.transport l F = δ ↔ ∀ i, δ.component l D (γ.degree i) (F.obj i.rep) :=
  (PreservesFusionRules.fusionGradings_eq_iff
    (PreservesFusionRules.of_tensor_equivalence k l F) γ δ).trans
      (γ.graded_iff_degrees δ F.asEquivalence).symm

/-- A grading is the transported grading precisely when each homogeneous
projection is intertwined by the given equivalence. -/
theorem transport_eq_iff_projectors :
    γ.transport l F = δ ↔ ∀ g X, (δ.degreeProjector g).app (F.obj X) =
      F.map ((γ.degreeProjector g).app X) := by
  let := F.additive_of_preserves_binary_products
  exact (γ.transport_eq_iff δ F).trans (δ.degreeProjector_map_iff γ F).symm

/-- A numerical test for the same transport, comparing dimensions in
each degree instead of comparing morphisms across the equivalence. -/
theorem transport_eq_iff_fpDim :
    γ.transport l F = δ ↔ ∀ g X, fusionFPDim l (δ.homogeneousPart g (F.obj X)).obj =
      fusionFPDim k (γ.homogeneousPart g X).obj := by
  let := F.additive_of_preserves_binary_products
  exact (γ.transport_eq_iff δ F).trans (δ.graded_iff_homogeneousPart_fpDim γ F)

variable (l) in
/-- A tensor equivalence preserves each individual homogeneous dimension. -/
theorem transport_fpDim (g : G) (X : C) :
    fusionFPDim l ((γ.transport l F).homogeneousPart g (F.obj X)).obj =
      fusionFPDim k (γ.homogeneousPart g X).obj :=
  (γ.transport_eq_iff_fpDim _ F).mp rfl g X

@[simp] theorem transport_id : γ.transport k (𝟭 C) = γ :=
  (γ.transport_eq_iff γ (𝟭 C)).mpr fun i => (γ.component_simple_rep _ i).mpr rfl

variable (l)

theorem transport_iso {H : C ⥤ D} [H.Monoidal] [H.IsEquivalence] (a : F ≅ H) :
    γ.transport l F = γ.transport l H := by
  refine (γ.transport_eq_iff _ F).mpr fun i => ?_
  exact ((γ.transport l H).component l D _).prop_of_iso (a.app i.rep).symm
    ((γ.transport_eq_iff _ H).mp rfl i)

theorem transport_comp (m : Type*) [Field m] [IsAlgClosed m] {E : Type*} [Category* E]
    [FusionCategory m E] [Fintype (SimpleClass E)]
    (H : D ⥤ E) [H.Monoidal] [H.IsEquivalence] :
    γ.transport m (F ⋙ H) = (γ.transport l F).transport m H := by
  let := H.additive_of_preserves_binary_products
  let d := γ.transport l F
  let b := d.transport m H
  refine (γ.transport_eq_iff b _).mpr fun i => ?_
  exact (b.component_iff_map d H ((d.transport_eq_iff b H).mp rfl) _ _).mp
    ((γ.transport_eq_iff d F).mp rfl i)

end

end FusionGrading
end CatLib

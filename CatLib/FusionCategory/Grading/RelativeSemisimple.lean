/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 22:33:47 +08:00
-/
module

public import CatLib.FusionCategory.Grading.RelativePivot
public import CatLib.FusionCategory.Center.SupportedAction
public import CatLib.FusionCategory.Center.NonzeroDimension
public import CatLib.TensorCategory.ExactSequence.Centrality.Trivial
public import CatLib.TensorCategory.Semisimple.GradingClassification
public import CatLib.TensorCategory.SubcategoryModular
public import CatLib.CategoryTheory.Semisimple.SupportIdempotent

/-!
# Semisimplicity of the relative center in arbitrary rank

The support projector for the tensor subcategory respects all the relative
crossings. Any epimorphism to the relative tensor unit thus restricts to an
epimorphism in the ordinary center of the tensor subcategory. If that center
is semisimple this splits, so the relative unit is projective.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits FusionCenter Idempotents
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

namespace IsTensorSubcategory

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [RigidCategory C]
    [MonoidalPreadditive C] {P : ObjectProperty C} [P.IsMonoidal] (h : IsTensorSubcategory P)
    (ss : ∀ X : C, IsFiniteSemisimple X)

local notation "R" => RelativeCenter P.ι
local notation "N" => P.FullSubcategory
local notation "S" => (P ∘ SimpleClass.rep)
local notation "E" => Semisimple.supportProjector S ss

include h ss

omit [P.IsMonoidal] in
theorem projection_tensor_left (U : N) (Y : C) :
    (E).app (U.obj ⊗ Y) = U.obj ◁ (E).app Y :=
  (Semisimple.map_supportProjector_iff_of_adjunction ss S ss S _
    (tensorLeftAdjunction (ᘁU.obj : C) U.obj)).mpr
    ⟨fun Z hz => (h.iff_support_of_semisimple (ss _)).mp
      (h.tensor U.property ((h.iff_support_of_semisimple (ss Z)).mpr hz)),
     fun Z hz => (h.iff_support_of_semisimple (ss _)).mp
      (h.tensor (h.dual U.property).1 ((h.iff_support_of_semisimple (ss Z)).mpr hz))⟩ Y

omit [P.IsMonoidal] in
theorem projection_tensor_right (U : N) (Y : C) :
    (E).app (Y ⊗ U.obj) = (E).app Y ▷ U.obj :=
  (Semisimple.map_supportProjector_iff_of_adjunction ss S ss S _
    (tensorRightAdjunction U.obj (U.objᘁ : C))).mpr
    ⟨fun Z hz => (h.iff_support_of_semisimple (ss _)).mp
      (h.tensor ((h.iff_support_of_semisimple (ss Z)).mpr hz) U.property),
     fun Z hz => (h.iff_support_of_semisimple (ss _)).mp
      (h.tensor ((h.iff_support_of_semisimple (ss Z)).mpr hz) (h.dual U.property).2)⟩ Y

/-- The ambient support projection is a relative central morphism. -/
def relativeProjection (X : R) : X ⟶ X where
  f := (E).app X.1
  comm U := by
    have e := (E).naturality (X.2.β U).hom
    change _ ≫ (E).app (U.obj ⊗ X.1) = (E).app (X.1 ⊗ U.obj) ≫ _ at e
    rw [h.projection_tensor_left, h.projection_tensor_right] at e
    exact e.symm

/-- An epimorphism to a supported object is already epic on the supported summand. -/
theorem supported_epi {X Y : R} (f : X ⟶ Y) [Epi f] (hy : P Y.1) :
    ∃ (Z : R) (i : Z ⟶ X), P Z.1 ∧ Epi (i ≫ f) := by
  let e := h.relativeProjection ss X
  have ee : e ≫ e = e :=
    RelativeCenter.Hom.ext (NatTrans.congr_app (Semisimple.supportProjector_idempotent ss S) _)
  obtain ⟨Z,i,q,hi,hq⟩ := IsIdempotentComplete.idempotents_split X e ee
  have he : i ≫ e = i := by rw [← hq, ← Category.assoc, hi, Category.id_comp]
  have hm : Mono i.f := by
    have w : i.f ≫ q.f = 𝟙 Z.1 := congrArg RelativeCenter.Hom.f hi
    exact mono_of_mono_fac w
  refine ⟨Z,i,?_,?_⟩
  · apply (h.iff_support_of_semisimple (ss _)).mpr
    apply (Semisimple.supportProjector_eq_id_iff ss S _).mp
    apply (cancel_mono i.f).mp
    erw [Category.id_comp]
    exact ((E).naturality i.f).symm.trans (congrArg RelativeCenter.Hom.f he)
  · apply epi_of_epi_fac (h := f) (f := q)
    rw [← Category.assoc, hq]
    apply RelativeCenter.Hom.ext
    change (E).app X.1 ≫ f.f = f.f
    have hY := (Semisimple.supportProjector_eq_id_iff ss S _).mpr
      ((h.iff_support_of_semisimple (ss _)).mp hy)
    erw [← (E).naturality f.f, hY, Category.comp_id]
    rfl

/-- A semisimple ordinary center makes every supported object projective
in the relative center, including its tensor unit. -/
theorem projective_supported [Abelian (Center P.FullSubcategory)]
    (sc : ∀ Z : Center N, IsFiniteSemisimple Z) (Y : R) (hy : P Y.1) :
    Projective Y := by
  constructor
  intro A B a b _
  let f := pullback.fst a b
  obtain ⟨Z,i,hz,epi⟩ := h.supported_epi ss f hy
  let V := RelativeCenter.inSubcategory Y hy
  let W := RelativeCenter.inSubcategory Z hz
  let I := RelativeCenter.ofSubcategory P
  let v := RelativeCenter.ofSubcategoryFullyFaithful P
  let g := v.preimage (X := W) (Y := V) (i ≫ f)
  have eg : I.map g = i ≫ f := v.map_preimage _
  have : Epi g := I.epi_of_epi_map (by rw [eg]; exact epi)
  let := projective_of_semisimple sc V
  let t := Projective.factorThru (𝟙 V) g
  have ht : I.map t ≫ i ≫ f = 𝟙 Y := by
    rw [← eg, ← I.map_comp, Projective.factorThru_comp, I.map_id]
    rfl
  refine ⟨I.map t ≫ i ≫ pullback.snd a b, ?_⟩
  rw [Category.assoc, Category.assoc, ← pullback.condition,
    ← Category.assoc i, ← Category.assoc]
  exact (congrArg (· ≫ a) ht).trans (Category.id_comp _)

variable (k : Type*) [Field k] [Linear k C] [IsTensorCategory k C]

/-- A tensor subcategory with finite simple support is fusion, even in
a semisimple ambient category with infinitely many simple objects. -/
@[instance_reducible] def fusionOfFiniteSupport
    (fin : Set.Finite {i : SimpleClass C | P i.rep}) : FusionCategory k N := by
  let := h.abelian
  let := h.rigidCategory
  have := h.preservesFiniteLimits_ι
  have := h.preservesFiniteColimits_ι
  let := LocallyFinite.of_faithful_exact k P.ι
  let : IsMultitensorCategory k N := {}
  let i (j : SimpleClass C) := projective_of_semisimple ss j.rep
  have eq : P = simpleSupport S :=
    funext fun X => propext (h.iff_support_of_semisimple (ss X))
  have fin' : Finite (SimpleClass N) := by
    rw [eq]
    let U : Set (SimpleClass C) := S
    let : Finite U := fin.to_subtype
    exact Finite.of_equiv U (simpleSupport.simpleEquiv U).symm
  have sem : ∀ X : N, IsFiniteSemisimple X := by
    have eq' : ∀ (Q : ObjectProperty C) (t : IsTensorSubcategory Q),
        Q = simpleSupport S → letI := t.abelian
                              ∀ X : Q.FullSubcategory, IsFiniteSemisimple X := by
      rintro Q t rfl
      exact simpleSupport.semisimple S ss
    exact eq' P h eq
  let := IsFusionCategory.ofSemisimple k N sem
    ((bijective_algebraMap_end_map_iff k P.ι P.fullyFaithfulι (𝟙_ N)).mp
      (IsTensorCategory.unit_scalars (k := k) (C := C)))
  exact FusionCategory.ofExisting k _

/-- Only the dimension of the test subcategory must be nonzero. -/
theorem relativeCenter_semisimple [IsAlgClosed k]
    (fin : Set.Finite {i : SimpleClass C | P i.rep})
    (nz : letI := h.rigidCategory
          TensorCategory.globalDim k N ≠ 0) :
    ∀ X : R, IsFiniteSemisimple X := by
  let := h.rigidCategory
  let := h.abelian
  let := h.fusionOfFiniteSupport ss k fin
  let := centerRigid (C := N)
  let := fusionCategory_center_of_intrinsicDim_ne_zero k N nz
  let := TensorCategory.ofExisting k C
  let := RelativeCenter.tensor (F := P.ι) k
  let : IsMultitensorCategory k R := {}
  exact (projective_unit_iff_semisimple k).mp
    (h.projective_supported ss (IsMultifusionCategory.semisimple (k := k)) _ h.unit)

end IsTensorSubcategory
end CatLib

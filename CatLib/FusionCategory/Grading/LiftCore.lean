/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 22:46:17 +08:00
-/
module

public import CatLib.FusionCategory.Grading.NeutralAction
public import CatLib.FusionCategory.Grading.IntegralCore

/-! # Lifting a characteristic Tannakian subcategory through gauging -/

@[expose] public section
noncomputable section
namespace CatLib.CrossedBraiding
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false

open FusionCenter FusionGrading
attribute [local instance] neutralFusionCategory Abelian.hasFiniteBiproducts
universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [Group G]
    {C : Type (u+1)} [Category.{u} C] [FusionCategory k C]
    [Fintype (SimpleClass C)] {γ : FusionGrading k C G}

    [CategoricalGroupAction G C] [TensorGroupAction k G C] (B : CrossedBraiding γ)
open CategoricalGroupAction EquivariantObject
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
set_option quotPrecheck false
set_option maxHeartbeats 850000
local notation "D" => γ.Component 1
local notation "P" => γ.component k C 1
local notation "U" => (γ.component k C 1).ι
variable [Fintype G]

attribute [local instance] ClosedSimpleClasses.fusionCategory
variable [NeZero (Fintype.card G : k)]
local notation "Q" => EquivariantObject G C

/-- A nontrivial characteristic Tannakian subcategory of the neutral
component gives one strictly larger than the canonical Rep(G) upstairs. -/
theorem larger_tannakian_containing_kernel [Fintype (SimpleClass (γ.Component 1))]
    [Fintype (SimpleClass (EquivariantObject G C))]
    (S : ClosedSimpleClasses k (γ.Component 1))
    (stable : letI := B.neutralBraidedFusion; S.Characteristic)
    (tan : letI := B.neutralBraidedFusion; S.Tannakian) (ne : S ≠ ⊥) :
    letI := B.gaugedFusion
    ∃ K : ClosedSimpleClasses k (EquivariantObject G C), K.Tannakian ∧
      (Fintype.card G : ℝ) < K.fpDim ∧
      ∀ X : EquivariantObject G C, IsSumOfTensorUnits X.obj → K.property X := by
  let := B.neutralBraided
  let := B.gauging
  let := B.neutralBraidedFusion
  let := B.gaugedFusion
  let := SimpleClass.fintype k S.Category
  let J := S.property.ι ⋙ (U)
  let ff := S.property.fullyFaithfulι.comp (P).fullyFaithfulι
  let T := FusionImage.classes (C := S.Category) k J ff
  have mem {X : C} (h : T.property X) :
      ∃ hx : (P) X, S.property (⟨X,hx⟩ : γ.Component 1) := by
    obtain ⟨Y,⟨e⟩⟩ := (FusionImage.property k J ff _).mp h
    let hx := (P).prop_of_iso e Y.obj.property
    exact ⟨hx,S.property.prop_of_iso ((P).isoMk e : Y.obj ≅ ⟨X,hx⟩) Y.property⟩
  have st (i : SimpleClass C) (hi : T.mem i) (g : G) :
      T.property ((act C g).obj i.rep) := by
    obtain ⟨hx,s⟩ := mem ((T.simple_rep i).mpr hi)
    let X : γ.Component 1 := ⟨i.rep,hx⟩
    let e := B.neutralAction g
    have hs : S.property (e.equiv.functor.obj X) :=
      (ClosedSimpleClasses.comapEquivalence_property k e.equiv S X).mp (by rw [stable e]; exact s)
    exact (FusionImage.property k J ff _).mpr ⟨⟨_,hs⟩,⟨Iso.refl _⟩⟩
  let K := T.comapTensor (EquivariantObject.forget G C)
  refine ⟨K,?_,?_,?_⟩
  · let F := K.property.ι ⋙ EquivariantObject.forget G C
    have h (X : K.Category) := mem ((T.comapTensor_property _ X.obj).mp X.property)
    let l (X : K.Category) := (h X).choose
    let L := (P).lift F l
    let m : L.Monoidal := monoidalLift (P) F l
    let br : L.Braided := { toMonoidal := m, braided := fun X Y => (P).hom_ext (by
      change (𝟙 _ ≫ 𝟙 _) ≫ (B.exchange X.obj.obj Y.obj).hom =
        (B.neutralIso (l X) Y.obj.obj).hom ≫ 𝟙 _ ≫ 𝟙 _
      erw [B.exchange_neutral (l X)]; simp) }
    let : L.Additive := ⟨fun {_ _ _ _} => (P).hom_ext F.map_add⟩
    let : L.Linear k := ⟨fun f c => (P).hom_ext (F.map_smul c f)⟩
    let : L.Faithful := ⟨fun q => F.map_injective (congrArg (fun f => f.hom) q)⟩
    let := BraidedFusionCategory.ofExisting k K.Category
    have sub (X : K.Category) : S.property (L.obj X) := (h X).choose_spec
    constructor
    · intro i hi Y hy
      let V : K.Category := ⟨i.rep,(K.simple_rep i).mpr hi⟩
      let W : K.Category := ⟨Y,hy⟩
      have c := (S.property_le_iff _).mpr tan.1 _ (sub V)
      rw [ClosedSimpleClasses.centralizer,centralizerClasses_property] at c
      exact (centralizes_map_iff K.property.ι V W).mpr
        ((centralizes_map_iff L V W).mp (c _ (sub W)))
    · intro X hx
      let V : K.Category := ⟨X,hx⟩
      have e := tan.2 _ (sub V)
      rw [drinfeldDimension_map,← drinfeldDimension_map k K.property.ι] at e
      exact e
  · change (Fintype.card G : ℝ) < (T.comapTensor _).fpDim
    rw [T.fpDim_equivariant st,show T.fpDim = S.fpDim from FusionImage.fpDim k J ff]
    have gt := ClosedSimpleClasses.strictMono_fpDim (bot_lt_iff_ne_bot.mpr ne)
    rw [ClosedSimpleClasses.bottom_eq_trivial,ClosedSimpleClasses.fpDim_trivial] at gt
    exact lt_mul_of_one_lt_right (by positivity) gt
  · intro X hx
    exact (T.comapTensor_property _ X).mpr ((ClosedSimpleClasses.property_le_iff ..).mpr
      T.trivial_le _ ((ClosedSimpleClasses.trivial_property _).mpr hx))

theorem larger_tannakian [Fintype (SimpleClass (γ.Component 1))]
    [Fintype (SimpleClass (EquivariantObject G C))]
    (S : ClosedSimpleClasses k (γ.Component 1))
    (stable : letI := B.neutralBraidedFusion; S.Characteristic)
    (tan : letI := B.neutralBraidedFusion; S.Tannakian) (ne : S ≠ ⊥) :
    letI := B.gaugedFusion
    ∃ K : ClosedSimpleClasses k (EquivariantObject G C), K.Tannakian ∧
      (Fintype.card G : ℝ) < K.fpDim := by
  obtain ⟨K,t,gt,_⟩ := B.larger_tannakian_containing_kernel S stable tan ne
  exact ⟨K,t,gt⟩

end CatLib.CrossedBraiding

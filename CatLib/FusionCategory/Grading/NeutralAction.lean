/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 22:44:27 +08:00
-/
module

public import CatLib.TensorCategory.Crossed.Induction
public import CatLib.CategoryTheory.Monoidal.LaxTensorLift
public import CatLib.TensorCategory.BraidedAutoequivalence

/-! # Braided autoequivalences on the neutral component of a crossed category -/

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
set_option maxHeartbeats 500000
local notation "D" => γ.Component 1
local notation "P" => γ.component k C 1
local notation "U" => (γ.component k C 1).ι
variable [Fintype G]

omit [Fintype G] in
theorem neutral_translate_equivariant (g : G) {X : C} (hx : (P) X) (Y : EquivariantObject G C) :
    μ (act C g) X Y.obj ≫ (act C g).map (B.neutralIso hx Y.obj).hom =
      (B.neutralIso (B.translate_neutral g hx) ((act C g).obj Y.obj)).hom ≫
        μ (act C g) Y.obj X := by
  have h := B.exchange_translate X Y g
  rw [B.exchange_neutral hx,B.exchange_neutral (B.translate_neutral g hx),
    B.neutralIso_right,← Category.assoc,← Category.assoc] at h
  have e := (cancel_mono ((Y.u g).hom ▷ (act C g).obj X)).mp h
  rw [← e,Category.assoc,Category.assoc,δ_μ,Category.comp_id]

/-- Inducing the second argument reduces braidedness of the action
to compatibility with the gauged exchange. -/
theorem neutral_translate (g : G) {X : C} (hx : (P) X) (Y : C) :
    μ (act C g) X Y ≫ (act C g).map (B.neutralIso hx Y).hom =
      (B.neutralIso (B.translate_neutral g hx) ((act C g).obj Y)).hom ≫ μ (act C g) Y X := by
  let F := act C g
  let i := inductionι G Y
  let m := F.map (i ▷ X)
  have r : m ≫ F.map ((inductionπ G Y) ▷ X) = 𝟙 _ := by
    unfold m i
    rw [← F.map_comp,← comp_whiskerRight,inductionι_π,id_whiskerRight,F.map_id]
  let : Mono m := mono_of_mono_fac r
  apply (cancel_mono m).mp
  unfold m F i
  rw [Category.assoc,Category.assoc,← Functor.map_comp,← B.neutralIso_right,
    Functor.map_comp,← μ_natural_left,← Category.assoc (B.neutralIso _ _).hom,← B.neutralIso_right,
    Category.assoc,← B.neutral_translate_equivariant g hx,μ_natural_right_assoc]

def neutralAction (g : G) :
    letI := B.neutralBraided
    LinearBraidedEquivalence k (γ.Component 1) (γ.Component 1) := by
  let := B.neutralBraided
  let F := (U) ⋙ act C g
  let h (X : γ.Component 1) := B.translate_neutral g X.property
  let L := (P).lift F h
  let m : L.Monoidal := monoidalLift (P) F h
  let br : L.Braided := { toMonoidal := m, braided := fun X Y => (P).hom_ext (by
    have t := B.neutral_translate g X.property Y.obj
    change (μ (act C g) _ _ ≫ (act C g).map (𝟙 _)) ≫ _ =
      _ ≫ μ (act C g) _ _ ≫ (act C g).map (𝟙 _)
    rw [(act C g).map_id,(act C g).map_id,Category.comp_id,Category.comp_id]
    exact t) }
  let ff : L.FullyFaithful := {
    preimage := fun f => F.preimage f.hom
    map_preimage := fun f => (P).hom_ext (F.map_preimage f.hom)
    preimage_map := fun f => F.preimage_map f }
  let := ff.full
  let := ff.faithful
  let : L.EssSurj := ⟨fun X => ⟨⟨_,B.translate_neutral g⁻¹ X.property⟩,
    ⟨(P).isoMk ((equivalence C g).counitIso.app X.obj)⟩⟩⟩
  let : L.IsEquivalence := {}
  exact { equiv := L.asEquivalence
          additive := ⟨fun {_ _ _ _} => (P).hom_ext F.map_add⟩
          linear := ⟨fun f c => (P).hom_ext (F.map_smul c f)⟩
          braided := br }

end CatLib.CrossedBraiding

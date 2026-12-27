/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:11:04 +08:00
-/
module

public import CatLib.FusionCategory.Grading.SectorCover
public import CatLib.FusionCategory.Grading.TaggedBraiding
public import CatLib.FusionCategory.Grading.BraidedCrossedExtension

/-! # Marking an extension by a central family on its homogeneous sectors -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory BraidedAut
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000
attribute [local instance] Abelian.hasFiniteBiproducts
open scoped Classical
set_option synthInstance.maxSize 4096
universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [Group G]
    {C K D : Type (u+1)} [Category.{u} C] [BraidedFusionCategory k C]
    [Category.{u} K] [MonoidalCategory K] [Category.{u} D] [FusionCategory k D]
    [Fintype (SimpleClass D)] [CategoricalGroupAction G D] [TensorGroupAction k G D]
    {γ : FusionGrading k D G} (B : CrossedBraiding γ)

namespace CrossedBraiding

/-- Bundle the grading and its action. -/
def total : Gauging.Crossed.{u,u+1} k G where
  carrier := D
  grading := γ
  crossing := B

/-- Mark a crossed grading by a fully faithful braided parametrization of
its neutral component. -/
def marked (hf : γ.IsFaithful)
    (V : C ⥤ D) [V.Monoidal] [V.Full] [V.Faithful] [V.Additive] [V.Linear k]
    (image : ∀ m, V.essImage m ↔ γ.component k D 1 m)
    (br : ∀ X Y (p : γ.component k D 1 (V.obj X)), μ V X Y ≫ V.map (β_ X Y).hom =
      (B.neutralIso p (V.obj Y)).hom ≫ μ V Y X) :
    BraidedCrossedExtension k G C :=
  letI := B.neutralBraided
  ⟨B.total,hf,γ.neutralEquivalence V image (fun X Y p _ => br X Y p)⟩

theorem marked_tensorator (hf : γ.IsFaithful)
    (V : C ⥤ D) [V.Monoidal] [V.Full] [V.Faithful] [V.Additive] [V.Linear k]
    (image : ∀ m, V.essImage m ↔ γ.component k D 1 m)
    (br : ∀ X Y (p : γ.component k D 1 (V.obj X)), μ V X Y ≫ V.map (β_ X Y).hom =
      (B.neutralIso p (V.obj Y)).hom ≫ μ V Y X)
    (X Y : C) : μ (B.marked hf V image br).inclusion X Y = μ V X Y := by
  change 𝟙 _ ≫ μ V X Y = _
  rw [Category.id_comp]

/-- Mark the extension with a prescribed action, retaining the grading,
crossed structure, and tensorator of the marking. -/
theorem exists_lifted (hf : γ.IsFaithful)
    (V : C ⥤ D) [V.Monoidal] [V.Full] [V.Faithful] [V.Additive] [V.Linear k]
    (image : ∀ m, V.essImage m ↔ γ.component k D 1 m)
    (br : ∀ X Y (p : γ.component k D 1 (V.obj X)), μ V X Y ≫ V.map (β_ X Y).hom =
      (B.neutralIso p (V.obj Y)).hom ≫ μ V Y X)
    {L : Discrete G ⥤ BraidedAut k C} [L.Monoidal] (w : B.LiftCrossing V L) :
    ∃ E : LiftedExtension L, E.extension.total = B.total := by
  let E := B.marked hf V image br
  let : (show C ⥤ D from E.inclusion).Monoidal := E.instMonoidalCarrierTotalInclusion
  suffices Nonempty (B.LiftCrossing E.inclusion L) by
    obtain ⟨z⟩ := this
    exact ⟨⟨E,z.toComparison hf⟩,rfl⟩
  have v (X Y : C) : μ E.inclusion X Y = μ V X Y :=
    B.marked_tensorator hf V image br X Y
  refine ⟨{
    iso := fun h X => w.iso h X
    natural := fun h j f X => w.natural h j f X
    charge := fun h _ _ f => w.charge h f
    right := fun h j p X => w.right h j p X
    product := fun h j X => w.product h j X
    tensor := ?_ }⟩
  intro g m hm X Y
  rw [comp_μ,v,v]
  have t := w.tensor hm X Y
  rw [comp_μ] at t
  exact t

end CrossedBraiding

namespace FusionGrading.SectorCover
variable {d : K → G} {I : K ⥤ D} [I.Monoidal] (c : γ.SectorCover d I)
    (Z : C ⥤ Center K) [Z.Braided]
local notation "F" => Z ⋙ Center.forget K
local notation "V" => (F) ⋙ I

/-- A central family whose braiding is the neutral crossing of the crossed extension. -/
structure Marking : Prop where
  image : ∀ m, (V).essImage m ↔ γ.component k D 1 m
  neutral : ∀ Y X (p : γ.component k D 1 ((V).obj Y)),
    (B.neutralIso p (I.obj X)).hom =
      (ChargeSquare.map I ((Z.obj Y).2.β X)).hom

namespace Marking
variable {Z B} (r : Marking B (I := I) Z)
include r

theorem braided (X Y : C) (p : γ.component k D 1 ((V).obj X)) :
    μ V X Y ≫ (V).map (β_ X Y).hom =
      (B.neutralIso p ((V).obj Y)).hom ≫ μ V Y X := by
  have j : μ F X Y ≫ (F).map (β_ X Y).hom =
      ((Z.obj X).2.β ((F).obj Y)).hom ≫ μ F Y X := by
    have u : ∀ X Y, μ F X Y = (μ Z X Y).f := by
      intro X Y
      change 𝟙 _ ≫ _ = _
      rw [Category.id_comp]
      rfl
    rw [u,u]
    change (μ Z X Y).f ≫ (Z.map (β_ X Y).hom).f = _
    rw [← Center.comp_f,Functor.Braided.braided]
    rfl
  erw [r.neutral X ((F).obj Y),ChargeSquare.map_hom,comp_μ,comp_μ (F) I Y X,Functor.comp_map,Category.assoc,
    ← I.map_comp,j,I.map_comp,Category.assoc,Category.assoc]
  erw [δ_μ_assoc]
  rfl

omit [BraidedFusionCategory k C] [Z.Braided] in
theorem neutral_rep (X Y : C) {n : K} (i : (F).obj Y ≅ n)
    (p : γ.component k D 1 (I.obj n)) :
    (ChargeSquare.map I ((whiskerRightIso i ((F).obj X)).symm ≪≫
      (Z.obj Y).2.β ((F).obj X) ≪≫ whiskerLeftIso ((F).obj X) i)).hom =
      (B.neutralIso p ((V).obj X)).hom := by
  have q := (r.image ((V).obj Y)).mp ⟨Y,⟨Iso.refl _⟩⟩
  apply (cancel_epi (I.map i.hom ▷ (V).obj X)).mp
  have s := ChargeSquare.map_square I (ChargeSquare.square ((Z.obj Y).2.β ((F).obj X)) i)
  erw [B.neutralIso_left q p,r.neutral Y ((F).obj X)]
  exact s.eq

end Marking
end FusionGrading.SectorCover
end CatLib

/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:56:57 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.MappedCrossing
public import CatLib.TensorCategory.Crossed.CoefficientExtraction
public import CatLib.FusionCategory.Grading.HomogeneousEnvelope

/-! # Reconstruction of the translation isomorphism

Pull back the target crossings on a homogeneous component. Right linearity
for the action of neutral objects is precisely the compatibility needed to
apply homogeneous coefficient extraction.
-/

@[expose] public section
noncomputable section
namespace CatLib.CrossedBraiding
open CategoryTheory MonoidalCategory CategoricalGroupAction
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {k G C D : Type*} [Field k] [IsAlgClosed k] [Group G]
    [Category* C] [FusionCategory k C] [Fintype (SimpleClass C)]
    [CategoricalGroupAction G C] [TensorGroupAction k G C]
    {γ : FusionGrading k C G} (B : CrossedBraiding γ)
    [Category* D] [FusionCategory k D] [Fintype (SimpleClass D)]
    [CategoricalGroupAction G D] [TensorGroupAction k G D]
    {τ : FusionGrading k D G} (A : CrossedBraiding τ)
    (e : γ.GradedEquivalence τ)
local notation "F" => e.equiv.functor
local notation "T" a:max => act C a
local notation "S" a:max => act D a

/-- The graded tensor equivalence preserves all neutral half-braidings. -/
def PreservesNeutral : Prop :=
  ∀ (M : C) (m : γ.component k C 1 M) (X : C),
    mapPair F (B.neutralIso m X).hom = (A.neutralIso (e.preserves _ _ m) ((F).obj X)).hom

namespace PreservesNeutral

variable {g : G} {X Y M : C}
private def pullCross (c : (F).obj Y ≅ (S g).obj ((F).obj X)) (m : γ.component k C g M) :
    M ⊗ X ≅ Y ⊗ M :=
  (F).preimageIso ((μIso F M X).symm ≪≫ A.cross (e.preserves _ _ m) ((F).obj X) ≪≫
    whiskerRightIso c.symm ((F).obj M) ≪≫ μIso F Y M)

omit [CategoricalGroupAction G C] [TensorGroupAction k G C] in
private theorem map_pullCross (c : (F).obj Y ≅ (S g).obj ((F).obj X)) (m : γ.component k C g M) :
    mapPair F (pullCross A e c m).hom = A.withMap (e.preserves _ _ m) c.inv := by
  simp [mapPair, pullCross, withMap]

variable {B A e} (p : B.PreservesNeutral A e)
include p in
private theorem extract (hf : γ.IsFaithful) (c : (F).obj Y ≅ (S g).obj ((F).obj X)) :
    ∃! i : (T g).obj X ≅ Y, ∀ M m, B.withMap m i.hom = (pullCross A e c (M := M) m).hom := by
  apply B.existsUnique_withMap hf g (fun _ m => pullCross A e c m)
  · intro M N m n f
    rw [mapPair_naturality F,map_pullCross,map_pullCross]
    exact A.withMap_left _ _ _ _
  · intro M N m n mn
    rw [mapPair_product F,map_pullCross,map_pullCross,p N n X]
    have a := e.preserves _ _ m
    have b := e.preserves _ _ n
    have ab : τ.component k D g ((F).obj M ⊗ (F).obj N) :=
      (τ.component k D g).prop_of_iso (μIso F M N).symm (e.preserves _ _ mn)
    rw [A.withMap_left ab (e.preserves _ _ mn)]
    simpa only [Category.assoc] using
      congrArg (· ≫ (F).obj Y ◁ μ F M N) (A.withMap_neutral a b ab c.inv)

include p in
theorem exists_translation (hf : γ.IsFaithful) (g : G) (X : C) :
    ∃ j : (S g).obj ((F).obj X) ≅ (F).obj ((T g).obj X),
      ∀ M (m : γ.component k C g M),
        A.withMap (e.preserves _ _ m) j.hom = mapPair F (B.cross m X).hom := by
  let c := e.equiv.counitIso.app ((S g).obj ((F).obj X))
  obtain ⟨i,qi,_⟩ := p.extract hf c
  refine ⟨c.symm ≪≫ (F).mapIso i.symm,fun M m => ?_⟩
  have w := congrArg (mapPair F) (qi M m)
  rw [withMap,mapPair_post,map_pullCross] at w
  rw [Iso.trans_hom, Iso.symm_hom, ← A.withMap_comp, ← w, Category.assoc, ← comp_whiskerRight]
  simp

omit [CategoricalGroupAction G C] [TensorGroupAction k G C] [CategoricalGroupAction G D]
    [TensorGroupAction k G D] in
theorem cancel_image (ht : τ.IsFaithful) (g : G) {U V : D} {f r : U ⟶ V}
    (q : ∀ M, γ.component k C g M → f ▷ (F).obj M = r ▷ (F).obj M) : f = r := by
  apply τ.cancel_component ht g
  intro W w
  let d := e.equiv.counitIso.app W
  apply (cancel_epi (U ◁ d.hom)).mp
  erw [whisker_exchange, whisker_exchange,
    q _ (e.symm.preserves g W w)]
  rfl

omit [CategoricalGroupAction G C] [TensorGroupAction k G C] in
theorem withMap_ext_image (ht : τ.IsFaithful) {X Y : D} {f r : (S g).obj X ⟶ Y}
    (q : ∀ M (m : γ.component k C g M),
      A.withMap (e.preserves _ _ m) f = A.withMap (e.preserves _ _ m) r) : f = r :=
  cancel_image (e := e) ht g fun M m =>
    (cancel_epi (A.cross (e.preserves _ _ m) X).hom).mp (q M m)

variable (hf : γ.IsFaithful) (ht : τ.IsFaithful)

/-- Action isomorphism recovered by homogeneous coefficient extraction. -/
def translation (g : G) : F ⋙ (S g) ≅ (T g) ⋙ F :=
  NatIso.ofComponents (fun X => (p.exists_translation hf g X).choose) (by
    intro X Y f
    apply withMap_ext_image (e := e) (A := A) ht
    intro M m
    change A.withMap _ ((S g).map ((F).map f) ≫ _) = A.withMap _ (_ ≫ (F).map ((T g).map f))
    rw [← A.withMap_right,← A.withMap_comp,(p.exists_translation hf g X).choose_spec M m,
      (p.exists_translation hf g Y).choose_spec M m,← mapPair_pre,← mapPair_post,B.naturality_right])

theorem translation_app (g : G) (X : C) (m : γ.component k C g M) :
    A.withMap (e.preserves _ _ m) ((p.translation hf ht g).hom.app X) =
      mapPair F (B.cross m X).hom :=
  (p.exists_translation hf g X).choose_spec M m

end PreservesNeutral
end CatLib.CrossedBraiding

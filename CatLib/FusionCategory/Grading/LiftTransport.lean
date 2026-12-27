/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:15:51 +08:00
-/
module

public import CatLib.FusionCategory.Grading.LiftMarkingChange
public import CatLib.FusionCategory.Grading.LiftedEquivalence

/-! # Transport of lift comparisons along crossed equivalences

First postcompose the comparison with the equivariant functor using its
lineators. Then change the marking by the given monoidal isomorphism.
The resulting comparison satisfies the original compatibility square.
-/

@[expose] public section
noncomputable section
namespace CatLib.CrossedBraiding.LiftComparison
open CategoryTheory MonoidalCategory CategoricalGroupAction BraidedAut
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096
universe u
section
variable {k G C D U : Type*} [Field k] [Group G]
    [Category* C] [BraidedFusionCategory k C]
    [Category* D] [FusionCategory k D] [CategoricalGroupAction G D] [TensorGroupAction k G D]
    [Category* U] [FusionCategory k U] [CategoricalGroupAction G U] [TensorGroupAction k G U]
    {F : C ⥤ D} [F.Monoidal] {H : C ⥤ U} [H.Monoidal]
    {L : Discrete G ⥤ BraidedAut k C} [L.Monoidal]
    (x : LiftComparison F L) (J : ModuleFunctor (Discrete G) D U) [J.toFunctor.Monoidal]
    (line : ∀ g : G, (lineatorIso J.toFunctor g).hom.IsMonoidal)

local notation "A" g:max => Functor.obj (BraidedAut.action L) (Discrete.mk g)
local notation "K" => J.toFunctor
local notation "t" g:max => lineatorIso (K) g

def postIso (g : G) : (F ⋙ (K)) ⋙ act U g ≅ (A g) ⋙ F ⋙ (K) :=
  Functor.associator F (K) (act U g) ≪≫ Functor.isoWhiskerLeft F (t g) ≪≫
  (Functor.associator F (act D g) (K)).symm ≪≫ Functor.isoWhiskerRight (x.iso g) (K) ≪≫
  Functor.associator (A g) F (K)

omit [FusionCategory k U] [TensorGroupAction k G U] [J.toFunctor.Monoidal] in
theorem postIso_app (g : G) (X : C) :
    (x.postIso J g).hom.app X =
      (t g).hom.app (F.obj X) ≫ (K).map ((x.iso g).hom.app X) := by
  simp [postIso]

/-- A functor with monoidal lineators carries the action comparison to
the composite marking. -/
def postcompose : LiftComparison (F ⋙ (K)) L where
  iso := x.postIso J
  monoidal g := by
    let := x.monoidal g
    let := line g
    exact inferInstanceAs (NatTrans.IsMonoidal
      ((Functor.associator F (K) (act U g)).hom ≫ Functor.whiskerLeft F (t g).hom ≫
        (Functor.associator F (act D g) (K)).inv ≫ Functor.whiskerRight (x.iso g).hom (K) ≫
        (Functor.associator (A g) F (K)).hom))
  product g h X := by
    have p : (act U g).map ((t h).hom.app (F.obj X)) ≫ (t g).hom.app ((act D h).obj (F.obj X)) ≫
        (K).map ((mulIso D g h).hom.app (F.obj X)) =
        (mulIso U g h).hom.app ((K).obj (F.obj X)) ≫ (t (g*h)).hom.app (F.obj X) :=
      EquivariantObject.lineator_mul J g h (F.obj X)
    have n := (t g).hom.naturality ((x.iso h).hom.app X)
    simp only [Functor.comp_map] at n
    simp only [postIso_app,Functor.comp_obj,Functor.comp_map,Functor.map_comp,Category.assoc]
    erw [← reassoc_of% p,← (K).map_comp,x.product,(K).map_comp,(K).map_comp,
      reassoc_of% n]
    rfl

/-- Transport along the functor and change the marking, retaining the
comparison square at every object of the base. -/
theorem exists_postcompose (line : ∀ g : G, (t g).hom.IsMonoidal)
    (i : F ⋙ (K) ≅ H) [i.hom.IsMonoidal] :
    ∃ y : LiftComparison H L, x.Preserves y J i := by
  refine ⟨(x.postcompose J line).changeMarking i,fun g X => ?_⟩
  rw [changeMarking_app]
  change _ = (x.postIso J g).hom.app X ≫ _
  rw [postIso_app,Category.assoc]

omit [J.toFunctor.Monoidal] in
/-- The marking square determines the transported comparison uniquely. -/
theorem Preserves.unique {y z : LiftComparison H L} {i : F ⋙ (K) ≅ H}
    (a : x.Preserves y J i) (b : x.Preserves z J i) : y = z := by
  have h : y.iso = z.iso := by
    funext g
    apply Iso.ext
    ext X
    exact (cancel_epi ((act U g).map (i.hom.app X))).mp ((a g X).symm.trans (b g X))
  cases y
  cases z
  cases h
  rfl

end

variable {k : Type u} {G : Type*} [Field k] [Group G] [IsAlgClosed k]
    {C : Type*} [Category* C] [BraidedFusionCategory k C]
    {L : Discrete G ⥤ BraidedAut k C} [L.Monoidal]
    {E E' : BraidedCrossedExtension k G C}

theorem exists_transport (x : LiftComparison E.inclusion L)
    (J : CrossedEquivalence E.total.crossing E'.total.crossing)
    (i : E.inclusion ⋙ J.equiv.toFunctor ≅ E'.inclusion) [i.hom.IsMonoidal] :
    ∃ y : LiftComparison E'.inclusion L, x.Preserves y J.equiv.toModuleFunctor i :=
  x.exists_postcompose J.toModuleFunctor J.lineator i

theorem existsUnique_transport (x : LiftComparison E.inclusion L)
    (J : CrossedEquivalence E.total.crossing E'.total.crossing)
    (i : E.inclusion ⋙ J.equiv.toFunctor ≅ E'.inclusion) [i.hom.IsMonoidal] :
    ∃! y : LiftComparison E'.inclusion L, x.Preserves y J.equiv.toModuleFunctor i := by
  obtain ⟨y,h⟩ := exists_transport x J i
  exact ⟨y,h,fun _ q => Preserves.unique x _ q h⟩

end CatLib.CrossedBraiding.LiftComparison

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 10:57:02 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.CrossedSystemPush
public import CatLib.FusionCategory.Grading.CrossedSystemMapCells
public import CatLib.FusionCategory.Grading.CrossedAssembly

/-! # The generator images attached to a frame -/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory MonoidalCategory Limits
open scoped Classical
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] {C : Type (u+1)} [Category.{u} C] [FusionCategory k C]
    [Fintype (SimpleClass C)] {G : Type u} [Group G] [Finite G]
    {B : Type (u+1)} [Category.{u} B] [FusionCategory k B] [Fintype (SimpleClass B)]
    (γ : FusionGrading k C G) (β : FusionGrading k B G)
attribute [local instance] Abelian.hasFiniteBiproducts
attribute [local instance] neutralFusionCategory
set_option maxHeartbeats 1200000
local notation "D" => γ.Component 1
variable {γ β}
namespace Frame
variable (P : γ.Frame)
local notation "I" => ObjectProperty.ι (γ.component k C 1)

open Category FactorTrees
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

open Functor.OplaxMonoidal FactorImage

omit [Finite G] in
theorem neutral_delta (X Y : D) : δ (I) X Y = 𝟙 (X.obj ⊗ Y.obj) := rfl

omit [Finite G] in
theorem neutral_pair {U V : D} {M L T : C} (a : U.obj ⊗ M ≅ T) (b : V.obj ⊗ L ≅ M) :
    FactorImage.pair (I) (U := U) (V := V) a b = nest a b := by
  apply Iso.ext
  erw [FactorImage.pair_hom,neutral_delta,id_whiskerRight,id_comp]

def native : P.reduced.data.Image (I) where
  line := P.X
  inv := P.inv
  cross := P.move
  product := P.factorIso
  natural g {V W} f := P.move_natural g f
  tensor g V W := by
    erw [neutral_delta,neutral_delta,whiskerLeft_id,comp_id,comp_id]
    exact P.psi_spec g V W
  double g h V := by
    rw [neutral_pair,neutral_pair]
    exact P.chi_spec g h V
  triple g h l := by
    unfold liftPair
    rw [neutral_pair,neutral_pair]
    exact P.omega_spec g h l

omit [Finite G] in
theorem native_eval (g h : G) (X Y : D) :
    (P.native.evalIso (g := g) (h := h) rfl X Y).hom =
      (P.evalIso (g := g) (h := h) rfl X Y).hom := by
  unfold CrossedSystem.Image.evalIso CrossedSystem.Image.lineEval liftPair
  rw [neutral_pair,neutral_pair,CrossedSystem.Image.prod_self]
  unfold evalIso lineEval
  rw [pair_self]
  rfl

def generatorMap (F : γ.GradedMaps β) : P.reduced.Mapping β where
  base := (I) ⋙ F.functor
  neutral V := F.preserves _ _ V.property
  image := P.native.push F.functor
  graded g := F.preserves _ _ (P.line g).property

def assemblyPresentation : γ.Presentation P.reduced.Part where
  generators := P.assembled.toTensorGenerators
  degree := P.reduced.degree
  member := P.assembly_support
  cover X := ⟨P.rep X,rfl,⟨P.repIso X⟩⟩


variable (F : γ.GradedMaps β)

def generatorIso : P.assembly ⋙ F.functor ≅ (P.generatorMap F).image.assembly :=
  NatIso.ofComponents (fun X =>
    let x : P.reduced.Pairs := X
    (Functor.Monoidal.μIso F.functor x.obj.obj (P.X x.degree)).symm) (by
      rintro ⟨g,X⟩ ⟨h,Y⟩ f
      by_cases e : g = h
      · subst h
        obtain ⟨r,rfl⟩ := (P.reduced.tag g).map_surjective (X := X) (Y := Y) f
        have s : P.assembly.map ((P.reduced.tag g).map r) = r.hom ▷ P.X g :=
          OrthogonalSum.fold_map P.slice r
        have t : (P.generatorMap F).image.assembly.map ((P.reduced.tag g).map r) =
            F.functor.map r.hom ▷ F.functor.obj (P.X g) :=
          OrthogonalSum.fold_map (P.generatorMap F).image.slice r
        rw [Functor.comp_map,s,t]
        exact (δ_natural_left F.functor r.hom (P.X g)).symm
      · rw [show f = 0 from OrthogonalSum.orthogonal f e]
        simp)

omit [Finite G] in
theorem generator_tensor (X Y : P.reduced.Part) :
    δ (P.assembly ⋙ F.functor) X Y ≫
        ((P.generatorIso F).hom.app X ⊗ₘ (P.generatorIso F).hom.app Y) =
      (P.generatorIso F).hom.app (X ⊗ Y) ≫ δ (P.generatorMap F).image.assembly X Y := by
  obtain ⟨g,V⟩ := X
  obtain ⟨h,W⟩ := Y
  have t := P.native.push_eval F.functor (rfl : g*h = g*h) V W
  rw [P.native_eval] at t
  rw [← assoc] at t
  exact t

instance : (P.generatorIso F).hom.IsMonoidal := by
  apply isMonoidal_of_tensor
  intro X Y
  apply (cancel_epi (δ (P.assembly ⋙ F.functor) X Y)).mp
  rw [Functor.Monoidal.δ_μ_assoc,← assoc,P.generator_tensor,assoc,Functor.Monoidal.δ_μ,comp_id]

def generatorCell : Cell ((P.assemblyPresentation.restrictMaps β).obj F)
    (P.generatorMap F).onPairs where
  iso := P.generatorIso F
  compatible := inferInstanceAs (P.generatorIso F).hom.IsMonoidal

variable (β)

/-- Every graded tensor functor out of the original category is given,
on products with the chosen lines, by its two generator comparisons. -/
def generatorEquivalence : P.reduced.Mapping β ≌ γ.GradedMaps β := by
  let R := CrossedSystem.LinearData.Mapping.realize P.reduced β
  let e := P.assemblyPresentation.gradedMapEquivalence β
  let ff := CrossedSystem.LinearData.Mapping.realizeFF P.reduced β
  let : R.IsEquivalence :=
    { full := ff.full
      faithful := ff.faithful
      essSurj := ⟨fun T => ⟨P.generatorMap (e.inverse.obj T),
        ⟨(asIso (show e.functor.obj (e.inverse.obj T) ⟶
          (P.generatorMap (e.inverse.obj T)).onPairs from P.generatorCell _)).symm ≪≫
          e.counitIso.app T⟩⟩⟩ }
  exact R.asEquivalence.trans e.symm

end Frame

end CatLib.FusionGrading

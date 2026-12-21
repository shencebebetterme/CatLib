/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 10:35:16 +08:00
-/
module

public import CatLib.FusionCategory.Grading.CrossedEvaluation
public import CatLib.CategoryTheory.Monoidal.FactorEvaluation
public import CatLib.TensorCategory.Grading.Crossed.Exact
public import CatLib.TensorCategory.Grading.Crossed.Neutral
public import CatLib.CategoryTheory.Monoidal.Marking

/-! # Assembling the homogeneous evaluation functor -/

@[expose] public section
noncomputable section
namespace CatLib.CrossedSystem.LinearData
open CategoryTheory
universe u
variable {k G : Type u} [Field k] [Group G] {D : Type (u+1)} [Category.{u} D] [Abelian D]
    [Linear k D] [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D]
    (S : LinearData k G D)

set_option backward.isDefEq.respectTransparency false
def linearGrading : LinearGrading k (Mat_ S.Part) G := ⟨S.grading⟩

end CatLib.CrossedSystem.LinearData

namespace CatLib.LinearGrading
open CategoryTheory MonoidalCategory Limits
open scoped Classical
universe u
variable {k : Type u} [Field k] {C : Type (u+1)} [Category.{u} C] [Abelian C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    {G : Type u} [Group G] (γ : LinearGrading k C G)
attribute [local instance] Abelian.hasFiniteBiproducts
set_option maxHeartbeats 1200000
variable {γ}
namespace Frame
variable (P : γ.Frame)
local notation "J" => γ.homogeneousInclusion
local notation "I" => ObjectProperty.ι (γ.component 1)

open Category FactorTrees
set_option backward.defeqAttrib.useBackward true
variable {g h m : G}
set_option backward.isDefEq.respectTransparency false

def twistIso (g : G) : P.twist g ⋙ (I) ⋙ tensorRight (P.X g) ≅ (I) ⋙ tensorLeft (P.X g) :=
  NatIso.ofComponents (P.move g) (fun f => P.move_natural g f)

def reduced : CrossedSystem.LinearData k G (γ.Component 1) where
  data := P.system
  compatible := P.system_coherent.toCompatible
  coherent := P.system_coherent
  add g := by
    let := (P.inv g).isEquivalence_tensorRight
    let := Functor.additive_of_iso (P.twistIso g).symm
    exact Functor.additive_of_comp_faithful (P.twist g) ((I) ⋙ tensorRight (P.X g))
  linear g := by
    let := (P.inv g).isEquivalence_tensorRight
    let := Functor.linear_of_iso k (P.twistIso g).symm
    exact linear_of_comp_faithful k (P.twist g) ((I) ⋙ tensorRight (P.X g))

abbrev slice (g : G) := (I) ⋙ tensorRight (P.X g)
def assembly : P.reduced.Part ⥤ C :=
  OrthogonalSum.fold (D := fun _ : G => γ.Component 1) P.slice

instance assemblyAdditive : P.assembly.Additive :=
  inferInstanceAs (OrthogonalSum.fold (D := fun _ : G => γ.Component 1) P.slice).Additive
instance assemblyLinear : P.assembly.Linear k :=
  inferInstanceAs ((OrthogonalSum.fold (D := fun _ : G => γ.Component 1) P.slice).Linear k)

theorem assembly_support (X : P.reduced.Part) :
    γ.component (P.reduced.degree X) (P.assembly.obj X) := by
  obtain ⟨g,V⟩ := X
  simpa only [one_mul] using! γ.tensor_support V.property (P.line g).property

def assemblyFF : P.assembly.FullyFaithful := by
  let (g : G) := (P.inv g).isEquivalence_tensorRight
  let : P.assembly.Faithful :=
    inferInstanceAs (OrthogonalSum.fold (D := fun _ : G => γ.Component 1) P.slice).Faithful
  let : P.assembly.Full := OrthogonalSum.fold_full (D := fun _ : G => γ.Component 1)
    P.slice fun {g h} X Y f a => γ.hom_eq_zero_of_ne (P.assembly_support ⟨g,X⟩)
      (P.assembly_support ⟨h,Y⟩) a f
  exact Functor.FullyFaithful.ofFullyFaithful _

def comparison (X Y : P.reduced.Part) :
    P.assembly.obj (X ⊗ Y) ≅ P.assembly.obj X ⊗ P.assembly.obj Y :=
  let x : P.reduced.Pairs := X
  let y : P.reduced.Pairs := Y
  P.evalIso (g := x.degree) (h := y.degree) rfl x.obj y.obj

theorem comparison_natural {X Y Z W : P.reduced.Part} (f : X ⟶ Y) (r : Z ⟶ W) :
    P.assembly.map (f ⊗ₘ r) ≫ (P.comparison Y W).hom =
      (P.comparison X Z).hom ≫ (P.assembly.map f ⊗ₘ P.assembly.map r) := by
  obtain ⟨g,A⟩ := X
  obtain ⟨j,B⟩ := Y
  obtain ⟨h,U⟩ := Z
  obtain ⟨l,V⟩ := W
  by_cases a : g = j
  case neg =>
    rw [show f = 0 from OrthogonalSum.orthogonal f a]
    simp [MonoidalCategory.tensorHom_def]
  by_cases b : h = l
  case neg =>
    rw [show r = 0 from OrthogonalSum.orthogonal r b]
    simp [MonoidalCategory.tensorHom_def]
  subst j l
  obtain ⟨x,rfl⟩ := (P.reduced.tag g).map_surjective (X := A) (Y := B) f
  obtain ⟨y,rfl⟩ := (P.reduced.tag h).map_surjective (X := U) (Y := V) r
  let F := OrthogonalSum.fold (D := fun _ : G => γ.Component 1) P.slice
  change F.map (P.reduced.products.map ((P.reduced.tag g).map x) ((P.reduced.tag h).map y)) ≫ _ =
    _ ≫ (F.map ((P.reduced.tag g).map x) ⊗ₘ F.map ((P.reduced.tag h).map y))
  rw [P.reduced.products_map]
  simp only [F,CrossedSystem.PreData.tag,OrthogonalSum.fold_map]
  exact joinPair_natural (P.pairAt rfl) _ _ x.hom y.hom _ (P.move_natural g y)


theorem assembly_transport {A X Y : γ.Component 1} (p : g*h = m)
    (f : A ≅ P.system.mul g h X Y) :
    P.assembly.map (P.reduced.tagIso p.symm f).hom ≫
        (P.evalIso (g := g) (h := h) rfl X Y).hom =
      f.hom.hom ▷ P.X m ≫ (P.evalIso p X Y).hom := by
  subst m
  change (OrthogonalSum.fold (D := fun _ : G => γ.Component 1) P.slice).map
    ((P.reduced.tag _).map f.hom) ≫ _ = _
  simp only [CrossedSystem.PreData.tag,OrthogonalSum.fold_map]
  rfl

theorem comparison_assoc (X Y Z : P.reduced.Part) :
    P.assembly.map (α_ X Y Z).inv ≫ (P.comparison (X ⊗ Y) Z).hom ≫
        (P.comparison X Y).hom ▷ P.assembly.obj Z =
      (P.comparison X (Y ⊗ Z)).hom ≫ P.assembly.obj X ◁ (P.comparison Y Z).hom ≫
        (α_ _ _ _).inv := by
  have e : P.assembly.map (α_ X Y Z).inv = P.assembly.map (P.reduced.app X Y Z).hom :=
    congrArg Iso.inv (show P.assembly.mapIso (α_ X Y Z) =
      P.assembly.mapIso (P.reduced.app X Y Z).symm from Iso.ext rfl)
  rw [e,← assoc]
  obtain ⟨g,A⟩ := X
  obtain ⟨h,B⟩ := Y
  obtain ⟨l,U⟩ := Z
  have t := P.assembly_transport (mul_assoc g h l)
    (P.system.reassociate l (g := g) (h := h) rfl rfl A B U)
  refine Eq.trans (congrArg (· ≫ _) t) ?_
  rw [assoc,← assoc (P.comparison _ _).hom]
  have a := subst_left (P.evalIso (g := g) (h := h) rfl A B)
    (P.pairAt (mul_assoc g h l)) (P.move (g*h) U)
  have b := subst_right A.obj (P.evalIso (g := h) (h := l) rfl B U)
    (P.pairAt (rfl : g*(h*l) = g*(h*l))) (P.move g (P.system.mul h l B U))
  exact (congrArg (_ ≫ ·) a).trans ((P.reassociate_eval l rfl rfl (mul_assoc g h l) rfl
    A B U).symm.trans (congrArg (· ≫ _) b.symm))

def rep {g : G} (X : γ.Component g) : P.reduced.Part :=
  ⟨g,(P.chart g).toFunctor.asEquivalence.inverse.obj X⟩

def repIso {g : G} (X : γ.Component g) : P.assembly.obj (P.rep X) ≅ X.obj :=
  (γ.component g).ι.mapIso ((P.chart g).toFunctor.asEquivalence.counitIso.app X)

def assemblyUnit : 𝟙_ C ≅ P.assembly.obj (𝟙_ P.reduced.Part) :=
  let X : γ.Component 1 := ⟨𝟙_ C,(γ.component 1).prop_unit⟩
  (P.repIso X).symm ≪≫ P.assembly.mapIso (λ_ (P.rep X)).symm ≪≫
    P.comparison _ _ ≪≫ whiskerLeftIso _ (P.repIso X) ≪≫ ρ_ _

instance : P.assembly.Monoidal :=
  (coreMonoidalOfAssociativity P.assembly P.assemblyUnit (fun X Y => (P.comparison X Y).symm)
    (by
      intro X Y Z W f r
      dsimp only [Iso.symm_hom]
      rw [Iso.comp_inv_eq, assoc, Iso.eq_inv_comp]
      exact (P.comparison_natural f r).symm)
    (by
      intro X Y Z
      have h : P.assembly.mapIso (α_ X Y Z).symm ≪≫ P.comparison (X ⊗ Y) Z ≪≫
          whiskerRightIso (P.comparison X Y) (P.assembly.obj Z) =
          P.comparison X (Y ⊗ Z) ≪≫ whiskerLeftIso (P.assembly.obj X) (P.comparison Y Z) ≪≫
            (α_ _ _ _).symm := Iso.ext (P.comparison_assoc X Y Z)
      simpa only [Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, CategoryTheory.Functor.mapIso_inv,
        whiskerLeftIso_inv, whiskerRightIso_inv, assoc] using congrArg Iso.inv h)).toMonoidal

def assembled : TensorGenerators k P.reduced.Part C where
  functor := P.assembly
  ff := P.assemblyFF
  generate X := by
    obtain ⟨n,V,⟨e⟩⟩ := γ.homogeneousGenerators.generate X
    let Z (i : Fin n) : γ.Component (V i).degree := ⟨(V i).obj,(V i).member⟩
    exact ⟨n,fun i => P.rep (Z i),
      ⟨biproduct.mapIso (fun i => P.repIso (Z i)) ≪≫ e⟩⟩

/-- Galindo §§3.3–3.4. Extracting the coherent outer action and forming its
crossed product recovers the original graded category. -/
def recover : P.reduced.linearGrading.GradedEquivalence γ where
  equiv := P.assembled.envelope
  preserves g X hx := by
    obtain ⟨V,⟨e⟩⟩ := P.reduced.represent (g := g) hx
    let Y : P.reduced.Part := (P.reduced.tag g).obj V
    exact (γ.component g).prop_of_iso
      ((P.assembled.restriction.app Y).symm ≪≫ P.assembled.envelope.functor.mapIso e)
      (P.assembly_support Y)

def recoverIso : P.reduced.singleton ⋙ P.recover.equiv.functor ≅ P.assembly :=
  P.assembled.restriction

instance : P.recoverIso.hom.IsMonoidal :=
  inferInstanceAs P.assembled.restriction.hom.IsMonoidal

end Frame

end CatLib.LinearGrading

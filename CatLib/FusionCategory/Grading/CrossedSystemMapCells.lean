/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 10:51:43 +08:00
-/
module

public import CatLib.FusionCategory.Grading.CrossedSystemMaps
public import CatLib.CategoryTheory.Monoidal.CrossedSystemCellCriterion

/-! # Full faithfulness on the two families of generator maps -/

@[expose] public section
noncomputable section
namespace CatLib.CrossedSystem.LinearData.Mapping
open CategoryTheory MonoidalCategory Limits
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option maxHeartbeats 1200000
universe u
variable {k G : Type u} [Field k] [Group G]
  {C D : Type (u+1)} [Category.{u} C] [Category.{u} D] [Abelian C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [Abelian D] [Linear k D]
    [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D]
  {S : LinearData k G C} {γ : LinearGrading k D G}
open LinearGrading Category
variable {T U : S.Mapping γ}
set_option backward.isDefEq.respectTransparency false

def pairIso (a : Image.OnPairs T.image U.image) : T.image.assembly ≅ U.image.assembly :=
  NatIso.ofComponents (fun X => a.obj (S.degree X) (show S.Pairs from X).obj) (by
    rintro ⟨g,X⟩ ⟨h,Y⟩ f
    by_cases p : g = h
    · subst h
      obtain ⟨x,rfl⟩ := (S.tag g).map_surjective (X := X) (Y := Y) f
      have t (V : S.Mapping γ) : V.image.assembly.map ((S.tag g).map x) =
          V.base.map x ▷ V.image.line g := OrthogonalSum.fold_map V.image.slice x
      rw [t,t]
      exact a.natural g x
    · rw [show f = 0 from OrthogonalSum.orthogonal f p]
      simp)

instance (a : Image.OnPairs T.image U.image) : (pairIso a).hom.IsMonoidal := by
  apply isMonoidal_of_tensor
  rintro ⟨g,X⟩ ⟨h,Y⟩
  change (T.image.evalIso (g := g) (h := h) rfl X Y).inv ≫
      (a.obj (g*h) (S.data.mul g h X Y)).hom =
    ((a.obj g X).hom ⊗ₘ (a.obj h Y).hom) ≫ (U.image.evalIso (g := g) (h := h) rfl X Y).inv
  rw [Iso.inv_comp_eq,← assoc,Iso.eq_comp_inv]
  exact a.tensor rfl X Y

def readCell (a : Cell T.onPairs U.onPairs) : Image.OnPairs T.image U.image where
  obj g X := a.iso.app ⟨g,X⟩
  natural g {X Y} f := by
    have t (V : S.Mapping γ) : V.onPairs.functor.map ((S.tag g).map f) =
        V.base.map f ▷ V.image.line g := OrthogonalSum.fold_map V.image.slice f
    rw [← t,← t]
    exact a.iso.hom.naturality (X := ⟨g,X⟩) (Y := ⟨g,Y⟩) ((S.tag g).map f)
  tensor {g h m} p X Y := by
    subst m
    have t := NatTrans.IsMonoidal.tensor (τ := a.iso.hom) (show S.Part from ⟨g,X⟩) ⟨h,Y⟩
    change (T.image.evalIso (g := g) (h := h) rfl X Y).inv ≫
        a.iso.hom.app ⟨g*h,S.data.mul g h X Y⟩ =
      (a.iso.hom.app ⟨g,X⟩ ⊗ₘ a.iso.hom.app ⟨h,Y⟩) ≫
        (U.image.evalIso (g := g) (h := h) rfl X Y).inv at t
    rw [Iso.inv_comp_eq,← assoc,Iso.eq_comp_inv] at t
    exact t

def onPairsEquiv (T U : S.Mapping γ) :
    Image.OnPairs T.image U.image ≃ Cell T.onPairs U.onPairs where
  toFun a := ⟨pairIso a⟩
  invFun := readCell
  left_inv _ := Image.OnPairs.ext fun _ _ => Iso.ext rfl
  right_inv _ := Cell.ext (Iso.ext (NatTrans.ext (funext fun _ => rfl)))

def cellEquiv (T U : S.Mapping γ) :
    Image.Change T.image U.image ≃ (T.onPairs ⟶ U.onPairs) :=
  (Image.cellEquiv T.image U.image).trans (onPairsEquiv T U)

instance : Groupoid (S.Mapping γ) where
  Hom T U := Image.Change T.image U.image
  id T := (cellEquiv T T).symm (𝟙 _)
  comp {T U V} a b := (cellEquiv T V).symm (cellEquiv T U a ≫ cellEquiv U V b)
  inv {T U} a := (cellEquiv U T).symm (Groupoid.inv (cellEquiv T U a))
  id_comp {T U} a := by simp
  comp_id {T U} a := by simp
  assoc {T U V W} a b c := by simp
  inv_comp {T U} a := by simp
  comp_inv {T U} a := by simp

variable (S γ)

/-- Induction on the pairs, with the two generator squares as morphisms. -/
def realize : S.Mapping γ ⥤ S.presentation.Maps γ where
  obj := onPairs
  map {T U} a := cellEquiv T U a
  map_id T := (cellEquiv T T).apply_symm_apply _
  map_comp {T _ V} _ _ := (cellEquiv T V).apply_symm_apply _

def realizeFF : (realize S γ).FullyFaithful where
  preimage {T U} := (cellEquiv T U).symm
  map_preimage {T U} := (cellEquiv T U).apply_symm_apply
  preimage_map {T U} := (cellEquiv T U).symm_apply_apply

abbrev viaInverse : S.Mapping γ ⥤ S.linearGrading.GradedMaps γ :=
  realize S γ ⋙ (S.presentation.gradedMapEquivalence γ).inverse

def compareInverse (T : S.Mapping γ) : (viaInverse S γ).obj T ≅ T.induce :=
  let e := S.presentation.gradedMapEquivalence γ
  e.fullyFaithfulFunctor.preimageIso (e.counitIso.app T.onPairs ≪≫
    (asIso (show e.functor.obj T.induce ⟶ T.onPairs from
      S.presentation.extendMapCell T.onPairs)).symm)

/-- Induction on all objects uses the given extension by finite sums. -/
def induction : S.Mapping γ ⥤ S.linearGrading.GradedMaps γ :=
  (viaInverse S γ).copyObj induce (compareInverse S γ)

def inductionFF : (induction S γ).FullyFaithful :=
  ((realizeFF S γ).comp (S.presentation.gradedMapEquivalence γ).fullyFaithfulInverse).ofIso
    ((viaInverse S γ).isoCopyObj induce (compareInverse S γ))

end CatLib.CrossedSystem.LinearData.Mapping

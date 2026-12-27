/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 13:45:24 +08:00
-/
module

public import CatLib.TensorCategory.Factorization.Dimension
public import CatLib.TensorCategory.DeligneTensorLift
public import CatLib.TensorCategory.Center.FiniteProducts
public import CatLib.CategoryTheory.Abelian.DeligneSquare
public import CatLib.CategoryTheory.Abelian.DeligneBiexact
public import CatLib.CategoryTheory.Abelian.DeligneTargetUniverse

/-! # Multiplication as a Deligne equivalence without semisimplicity -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory
open scoped Classical
open FiniteTensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
namespace FiniteFactorization

universe u v w
variable {k : Type u} [Field k] [IsAlgClosed k] {A C : Type*} {B : Type v}
    [Category.{u} A] [Category.{u} B] [Category.{u} C]
    [FiniteTensorCategory k A] [FiniteTensorCategory k B] [FiniteTensorCategory k C]
    {i : A ⥤ B} [i.Additive] [i.Monoidal] [IsTensorFunctor k i] [i.Full]
    {j : C ⥤ B} [j.Additive] [j.Monoidal] [IsTensorFunctor k j] [j.Full]

/-- The ordered multiplication, linear and exact in each variable. -/
def multiplication (k : Type u) [Field k] {A C : Type*} {B : Type v}
    [Category.{u} A] [Category.{u} B] [Category.{u} C]
    [FiniteTensorCategory k A] [FiniteTensorCategory k B] [FiniteTensorCategory k C]
    (i : A ⥤ B) [i.Additive] [i.Monoidal] [IsTensorFunctor k i]
    (j : C ⥤ B) [j.Additive] [j.Monoidal] [IsTensorFunctor k j] :
    RightExactBilinearFunctor k A C B := by
  exact (MultiringCategory.tensorBilinear k B).precompose
    ⟨i,TensorFunctor.colimits k,inferInstance⟩ ⟨j,TensorFunctor.colimits k,inferInstance⟩

variable {E : Type (u+1)} [Category.{u} E] [Abelian E] [Linear k E] [FiniteAbelianCategory k E]
    (T : DeligneTensorProduct.{u,u+1} k A C E)
open DeligneTensorProduct

omit [i.Full] [j.Full] in
/-- It suffices to compare the extension on exterior objects, even when the
target has a different object universe from the chosen Deligne model. -/
theorem equivalence_of_exterior (a : Matching (k := k) i j)
    (F : E ⥤ B) [F.Linear k] [PreservesFiniteColimits F]
    (b : T.tensor.obj ⋙ F ≅ (multiplication k i j).obj) : F.IsEquivalence := by
  let H := multiplication k i j
  let : F.Additive := rightExactFunctor_le_additiveFunctor _ _ _ (inferInstanceAs (PreservesFiniteColimits F))
  let := TensorFunctor.limits k (F := i)
  let := TensorFunctor.limits k (F := j)
  have lim : PreservesFiniteLimits F := by
    apply T.preservesFiniteLimits_of_biexact (split_of_isAlgClosed A k)
    · intro Y
      let t : Prod.sectL A Y ⋙ H.obj ≅ i ⋙ tensorRight (j.obj Y) :=
        NatIso.ofComponents (fun _ => Iso.refl _) (by
          intro X Z f
          change (i.map f ⊗ₘ j.map (𝟙 Y)) ≫ 𝟙 _ = 𝟙 _ ≫ i.map f ▷ j.obj Y
          simp)
      let := MultiringCategory.tensorRight_lex k (j.obj Y)
      exact preservesFiniteLimits_of_natIso (t.symm ≪≫ Functor.isoWhiskerLeft _ b.symm)
    · intro X
      let t : Prod.sectR X C ⋙ H.obj ≅ j ⋙ tensorLeft (i.obj X) :=
        NatIso.ofComponents (fun _ => Iso.refl _) (by
          intro Y Z f
          change (i.map (𝟙 X) ⊗ₘ j.map f) ≫ 𝟙 _ = 𝟙 _ ≫ i.obj X ◁ j.map f
          simp)
      let := MultiringCategory.tensorLeft_lex k (i.obj X)
      exact preservesFiniteLimits_of_natIso (t.symm ≪≫ Functor.isoWhiskerLeft _ b.symm)
  obtain ⟨e,m⟩ := a
  let P := SimpleProjectiveCovers.choose k E
  let Q := SimpleProjectiveCovers.choose k B
  refine P.equivalence_of_matching k Q F (T.exteriorSimpleEquiv.symm.trans e) ?_ ?_
  · intro s
    obtain ⟨p,rfl⟩ := T.exteriorSimpleEquiv.surjective s
    simp only [Equiv.trans_apply,Equiv.symm_apply_apply]
    exact ⟨F.mapIso (T.exteriorSimpleRepIso p) ≪≫ b.app _ ≪≫ (m p).1.some.symm⟩
  · intro s
    obtain ⟨p,rfl⟩ := T.exteriorSimpleEquiv.surjective s
    simp only [Equiv.trans_apply,Equiv.symm_apply_apply]
    exact ⟨F.mapIso (T.exteriorProjectiveCoverIso (SimpleProjectiveCovers.choose k A)
      (SimpleProjectiveCovers.choose k C) P p) ≪≫ b.app _ ≪≫ (m p).2.some.symm⟩

omit [i.Full] [j.Full] in
theorem lift_equivalence_retarget (a : Matching (k := k) i j) :
    (T.retarget.{v}.lift (multiplication k i j)).obj.IsEquivalence := by
  let H := multiplication k i j
  let L := T.retarget.{v}.lift H
  let : PreservesFiniteColimits L.obj := L.property.1
  let : L.obj.Linear k := L.property.2
  exact equivalence_of_exterior T a L.obj (T.retarget.{v}.liftIso H)

omit [i.Full] [j.Full] in
theorem Matching.universal (a : Matching (k := k) i j) (D : Type w) [Category.{u} D]
    [Abelian D] [Linear k D] : (deligneRestriction k D (multiplication k i j)).IsEquivalence := by
  obtain ⟨E,c,ab,l,f,⟨T⟩⟩ := exists_finiteAbelianDeligne.{u,u+1} k A C
  let := lift_equivalence_retarget T a
  let S := T.retarget.{v}
  let H := multiplication k i j
  let e := (S.lift H).obj.asEquivalence
  let : e.functor.Linear k := (S.lift H).property.2
  let r : A ≌ A := CategoryTheory.Equivalence.refl
  let s : C ≌ C := CategoryTheory.Equivalence.refl
  let : r.functor.Linear k := inferInstanceAs ((𝟭 A).Linear k)
  let : s.functor.Linear k := inferInstanceAs ((𝟭 C).Linear k)
  exact (T.retarget.{w}.ofSquare r s e H (S.liftIso H).symm).universal D

/-- The product with multiplication as its exterior functor, on objects
and morphisms. -/
def Matching.product (a : Matching (k := k) i j) : DeligneTensorProduct.{u,v} k A C B where
  tensor := multiplication k i j
  universal D _ _ _ := a.universal D

section
variable {B : Type (u+1)} [Category.{u} B] [FiniteTensorCategory k B]
    {i : A ⥤ B} [i.Additive] [i.Monoidal] [IsTensorFunctor k i]
    {j : C ⥤ B} [j.Additive] [j.Monoidal] [IsTensorFunctor k j]

theorem lift_equivalence (a : Matching (k := k) i j) :
    (T.lift (multiplication k i j)).obj.IsEquivalence :=
  lift_equivalence_retarget T a

end
end FiniteFactorization
end CatLib

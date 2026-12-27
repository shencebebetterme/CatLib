/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 18:37:09 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.DeligneExteriorHom
public import CatLib.CategoryTheory.Abelian.DeligneProduct.Simples
public import CatLib.CategoryTheory.Semisimple.Deligne
public import CatLib.CategoryTheory.Semisimple.FunctorEquivalence
public import CatLib.FusionCategory.Equivalence
import CatLib.CategoryTheory.Semisimple.Multiplicity
import CatLib.Models.GradedVec.LineTensor

/-! # Comparing a Deligne product to a split semisimple target

A separately right-exact bilinear functor extends to an equivalence when its
values on simple pairs represent all simple classes without repetition.
Equivalently, the canonical map on tensor products of Hom spaces is an
isomorphism and pure pairs generate the target under finite sums. This
second criterion does not assume semisimplicity of the target.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits
namespace CatLib
universe u v
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

/-- Over a splitting field the completion under finite sums has precisely
the expected simple objects, with no tensor structures or finiteness of
the set of simple classes required. -/
theorem TensorCategory.IsDeligneProduct.split_of_semisimple
    {k : Type*} [Field k] {C D A : Type*} [Category.{v} C] [Category.{v} D] [Category.{v} A]
    [Abelian C] [Abelian D] [Abelian A] [Linear k C] [Linear k D] [Linear k A]
    {F : C × D ⥤ A} (h : TensorCategory.IsDeligneProduct k F)
    (sc : IsSplit k C) (sd : IsSplit k D)
    (hc : ∀ X : C, IsFiniteSemisimple X) (hd : ∀ Y : D, IsFiniteSemisimple Y) :
    IsSplit k A ∧ (∀ Z : A, IsFiniteSemisimple Z) ∧
      ∃ e : SimpleClass C × SimpleClass D ≃ SimpleClass A,
        ∀ i j, Nonempty (F.obj (i.rep, j.rep) ≅ (e (i,j)).rep) := by
  let : HasSimpleBiproducts C := ⟨fun X => (hasSimpleBiproduct_iff X).mpr (hc X)⟩
  let : HasSimpleBiproducts D := ⟨fun Y => (hasSimpleBiproduct_iff Y).mpr (hd Y)⟩
  obtain ⟨o, s, dec⟩ := h.simplePairs_of_split
    (fun i => HasScalarEnd.of_bijective (sc i.rep))
    (fun j => HasScalarEnd.of_bijective (sd j.rep))
  obtain ⟨ss, simple, inj, surj⟩ := CategoryTheory.Semisimple.isSemisimple_of_forall_decomposition
    o (fun p => (s p).exists_smul) (fun p => (s p).id_ne_zero) dec
  refine ⟨?_, HasSimpleBiproducts.semisimple, SimpleClass.equivOfComplete _ inj surj,
    fun i j => ⟨(@SimpleClass.repOfIso _ _ _ _ (simple (i,j))).symm⟩⟩
  intro X hx
  obtain ⟨p, ⟨a⟩⟩ := surj X hx
  exact bijective_algebraMap_end_of_iso a.symm (s p).bijective_algebraMap

namespace DeligneTensorProduct
section Split
variable {k I J : Type u} [Field k] [Finite I] [Finite J] {C D A P : Type (u+1)}
  [Category.{u} C] [Category.{u} D] [Category.{u} A] [Category.{u} P]
  [Abelian C] [Abelian D] [Abelian A] [Abelian P] [Linear k C] [Linear k D] [Linear k A] [Linear k P]
  [LocallyFinite k C] [LocallyFinite k D]
  (T : DeligneTensorProduct.{u,u+1} k C D P) (H : RightExactBilinearFunctor k C D A)
  (c : I ≃ SimpleClass C) (d : J ≃ SimpleClass D)
  (sc : IsSplit k C) (sd : IsSplit k D) (sa : IsSplit k A)
  (hc : ∀ X : C, IsFiniteSemisimple X) (hd : ∀ Y : D, IsFiniteSemisimple Y) (ha : ∀ Z : A, IsFiniteSemisimple Z)
  (e : I × J ≃ SimpleClass A) (rep : ∀ i j, H.obj.obj ((c i).rep, (d j).rep) ≅ (e (i,j)).rep)

/-- The lift takes any chosen simple representative to the value of the
bifunctor on the corresponding pair of simple representatives. -/
def liftRepIso (i : SimpleClass P) :
    let p := (simpleEquiv c d sc sd hc hd T).symm i
    (T.lift H).obj.obj i.rep ≅ H.obj.obj ((c p.1).rep, (d p.2).rep) :=
  let b := simpleEquiv c d sc sd hc hd T
  (T.lift H).obj.mapIso (eqToIso (congrArg SimpleClass.rep (b.apply_symm_apply i).symm) ≪≫
    simpleEquivRepIso c d sc sd hc hd T (b.symm i)) ≪≫ (T.liftIso H).app _

include c d sc sd hc hd

include T in
/-- The comparison with the graded model transfers finite semisimplicity
to any chosen universal product of the split semisimple factors. -/
theorem semisimple_of_split (X : P) : IsFiniteSemisimple X := by
  let cmp := T.comparison (ofSplitSemisimple c d sc sd hc hd)
  let : cmp.functor.Additive := rightExactFunctor_le_additiveFunctor _ _ _ (T.lift _).property.1
  exact isFiniteSemisimple_of_equivalence cmp (GradedVec.semisimple k) X

include sa ha e rep in
/-- The equivalence functor is the actual extension of the specified bifunctor. -/
theorem isEquivalence_lift_of_simplePairs : (T.lift H).obj.IsEquivalence := by
  let L := T.lift H
  let : L.obj.Additive := rightExactFunctor_le_additiveFunctor _ _ _ L.property.1
  let : L.obj.Linear k := L.property.2
  let b := simpleEquiv c d sc sd hc hd T
  exact SimpleClass.isEquivalence_of_simpleEquiv L.obj (b.symm.trans e)
    (fun i => T.liftRepIso H c d sc sd hc hd i ≪≫ rep (b.symm i).1 (b.symm i).2)
    sa (T.semisimple_of_split c d sc sd hc hd) ha

/-- In a split semisimple product the finite-sum and Hom conditions
characterize equivalence of the specified right-exact extension. -/
theorem isDeligneProduct_iff_isEquivalence_lift :
    TensorCategory.IsDeligneProduct k H.obj ↔ (T.lift H).obj.IsEquivalence := by
  constructor
  · intro h
    obtain ⟨sa, ha, e, rep⟩ := h.split_of_semisimple sc sd hc hd
    exact T.isEquivalence_lift_of_simplePairs H c d sc sd sa hc hd ha
      ((c.prodCongr d).trans e) (fun i j => (rep (c i) (d j)).some)
  · intro h
    let L := (T.lift H).obj
    let : L.Additive := rightExactFunctor_le_additiveFunctor _ _ _ (T.lift H).property.1
    refine ⟨inferInstance, fun X X' Y Y' =>
      ⟨LinearEquiv.ofBijective _
        (T.mapTensor_bijective_of_fullyFaithful_lift H (.ofFullyFaithful L) X X' Y Y'),
        fun f g => H.mapTensor_tmul f g⟩, fun Z => ?_⟩
    obtain ⟨n, v, ⟨a⟩⟩ := (T.semisimple_of_split c d sc sd hc hd
      (L.objPreimage Z)).exists_rep_decomposition
    let b := simpleEquiv c d sc sd hc hd T
    let V (i : Fin n) := (v i).rep
    let X (i : Fin n) := (c (b.symm (v i)).1).rep
    let Y (i : Fin n) := (d (b.symm (v i)).2).rep
    let U (i : Fin n) := H.obj.obj (X i, Y i)
    let e (i : Fin n) : L.obj (V i) ≅ U i := T.liftRepIso H c d sc sd hc hd (v i)
    exact ⟨n, X, Y, biproduct.bicone U, ⟨biproduct.isBilimit U⟩,
      ⟨(biproduct.mapIso e).symm ≪≫ (L.mapBiproduct V).symm ≪≫ L.mapIso a.symm ≪≫
        L.objObjPreimageIso Z⟩⟩

end Split

/-- For multifusion categories over an algebraically closed field the
criterion needs no choice of simple labels. -/
theorem isDeligneProduct_iff_isEquivalence_lift_of_multifusion
    {k : Type u} [Field k] [IsAlgClosed k] {C D A P : Type (u+1)}
    [Category.{u} C] [Category.{u} D] [Category.{u} A] [Category.{u} P]
    [MultifusionCategory k C] [MultifusionCategory k D]
    [Abelian A] [Abelian P] [Linear k A] [Linear k P]
    (T : DeligneTensorProduct.{u,u+1} k C D P) (H : RightExactBilinearFunctor k C D A) :
    TensorCategory.IsDeligneProduct k H.obj ↔ (T.lift H).obj.IsEquivalence :=
  T.isDeligneProduct_iff_isEquivalence_lift H (labelEquiv k C) (labelEquiv k D)
    (split_of_isAlgClosed _ k) (split_of_isAlgClosed _ k)
    (IsMultifusionCategory.semisimple (k := k)) (IsMultifusionCategory.semisimple (k := k))

end DeligneTensorProduct
end CatLib

/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:42:48 +08:00
-/
module

public import CatLib.FusionCategory.SuperWitt.EmbeddingTransfer

/-!
# Descent of Witt classes to a small field of definition

Specializing an étale algebra preserves the Lagrangian property, since
both the dimension and the multiplicity of the unit can be read on the
same underlying object. Thus zero classes can be detected in either field.

Part of quantum-topology 4934c65, R0765, copyright 2026 Anthropic PBC,
Apache-2.0.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory ScalarExtension
open scoped Classical ScalarExtension CategoryTheory.Obj
attribute [local instance] Abelian.hasFiniteBiproducts ScalarExtension.linear
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
variable {K : Type} {L : Type*} [Field K] [Field L] [IsAlgClosed K] [IsAlgClosed L]
    [CharZero K] [CharZero L]

namespace BraidedBaseChange

omit [CharZero L] in
theorem dimension {B : Type 1} [Category.{0} B] [BraidedFusionCategory K B]
    {C : Type*} [Category* C] [BraidedFusionCategory L C]
    (a : BraidedBaseChange K L B C) (V : B) :
    fusionFPDim L (a.F.obj V) = fusionFPDim K V := by
  let := SimpleClass.fintype K B
  let := SimpleClass.fintype L C
  rw [fusionFPDim_sum_simples,fusionFPDim_sum_simples K,← a.common.labels.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← a.common.fpDim]
  have e := (Linear.homCongr L (a.repIso i) (Iso.refl (a.F.obj V))).finrank_eq
  exact congrArg (fun n : ℕ => (n:ℝ) * fusionFPDim K i.rep)
    (e.trans (a.finrank _ V).symm)

variable {X : Witt.Model K} {Y : Witt.Model L} (a : BraidedBaseChange K L X.C Y.C)

include a in
omit [CharZero L] in
theorem lagrangian : Witt.HasLagrangian Y ↔ Witt.HasLagrangian X := by
  constructor
  · rintro ⟨A,⟨⟨c,sep⟩,d⟩,q⟩
    let := a.field.toAlgebra
    let E := a.comparison rfl
    let G := E.symm.equiv.functor
    let U := G.obj A.X
    let : MonObj ((of K L X.C).obj U.right) := G.monObjObj A.X
    have et : IsEtaleAlgebraObject ((of K L X.C).obj U.right) :=
      show IsEtaleAlgebraObject (G.obj A.X) from ⟨inferInstance,sep.map G A.X⟩
    obtain ⟨m,hm⟩ := etale_descent (K:=K) (L:=L) U.right et
    let := m
    let i : a.F.obj U.right ≅ A.X := E.equiv.counitIso.app A.X
    refine ⟨Mon.mk U.right,⟨hm,(a.unit_multiplicity i.symm).symm.trans d⟩,?_⟩
    change fusionFPDim K U.right ^ 2 = _
    rw [← a.dimension,fusionFPDim_iso L i,q,a.common.globalFPDim]
  · rintro ⟨A,⟨⟨c,sep⟩,d⟩,q⟩
    let := a.F.monObjObj A.X
    have et : IsEtaleAlgebraObject (a.F.obj A.X) := ⟨inferInstance,sep.map a.F A.X⟩
    refine ⟨Mon.mk (a.F.obj A.X),⟨et,(a.unit_multiplicity (Iso.refl _)).trans d⟩,?_⟩
    change fusionFPDim L (a.F.obj A.X) ^ 2 = _
    rw [a.dimension,q,a.common.globalFPDim]

include a in
theorem zero : Witt.classOf Y = 0 ↔ Witt.classOf X = 0 := by
  rw [Witt.class_eq_zero_iff_hasLagrangian, Witt.class_eq_zero_iff_hasLagrangian, a.lagrangian]

include a in
omit [CharZero L] in
theorem pointed : IsPointedTensorCategory (C:=Y.C) ↔ IsPointedTensorCategory (C:=X.C) := by
  let := SimpleClass.fintype K X.C
  let := SimpleClass.fintype L Y.C
  rw [pointed_iff_globalFPDim_eq_rank K,pointed_iff_globalFPDim_eq_rank L,
    a.common.globalFPDim,Fintype.card_congr a.labels]

end BraidedBaseChange

namespace Witt

/-- A nondegenerate model over a fixed small field of definition. -/
structure SmallForm (K : Type) {L : Type*} [Field K] [Field L] [Algebra K L]
    (X : Model L) where
  model : Model K
  a : BraidedBaseChange K L model.C X.C
  field : a.field = algebraMap K L

namespace SmallForm
variable [Algebra K L] {X Y Z : Model L} (x : SmallForm K X) (y : SmallForm K Y)
    (z : SmallForm K Z)

theorem exists_form (e : K ≃+* algebraicClosure ℚ L)
    (he : BraidedBaseChange.scalarMap e = algebraMap K L) (X : Model L) :
    Nonempty (SmallForm K X) := by
  obtain ⟨B,c,b,a,h⟩ := BraidedBaseChange.exists_descent e X.C
  exact ⟨⟨ofCategory K B (a.common.nondegenerate_iff.mpr X.nd),a,h.trans he⟩⟩

theorem exists_extension (e : K ≃+* algebraicClosure ℚ L)
    (he : BraidedBaseChange.scalarMap e = algebraMap K L) (U : Model K) :
    ∃ (X : Model L) (a : BraidedBaseChange K L U.C X.C), a.field = algebraMap K L := by
  obtain ⟨C,c,b,a,h⟩ := BraidedBaseChange.exists_extension e U.C
  exact ⟨ofCategory L C (a.common.nondegenerate_iff.mp U.nd),a,h.trans he⟩

omit [CharZero L] in
theorem equiv (t : LinearBraidedEquivalence L X.C Y.C) :
    Nonempty (LinearBraidedEquivalence K x.model.C y.model.C) := by
  obtain ⟨i,_⟩ := (x.a.down x.field).embedding (y.a.down y.field)
    { F := t.equiv.functor, ff := t.equiv.fullyFaithfulFunctor }
  let := FusionImage.isEquivalence_of_globalFPDim K i.F i.ff
    (x.a.common.globalFPDim.trans ((fusionGlobalFPDim_equivalence L t.equiv).trans
      y.a.common.globalFPDim.symm))
  exact ⟨ChangeField.comparison K i.F⟩

theorem product (p : Product X Y Z) : Nonempty (Product x.model y.model z.model) := by
  let r := z.a.down z.field
  obtain ⟨i,hi⟩ := (x.a.down x.field).embedding r { F := p.F, ff := p.ff }
  obtain ⟨j,hj⟩ := (y.a.down y.field).embedding r { F := p.G, ff := p.gg }
  refine ⟨{ F := i.F, G := j.F, ff := i.ff, gg := j.ff, centralizer :=
    FusionImage.centralizer_of_globalFPDim K i.F i.ff j.F j.ff z.model.nd ?_ ?_ }⟩
  · intro V T
    obtain ⟨U,a⟩ := hi V
    obtain ⟨W,b⟩ := hj T
    exact r.centralizes a b ((p.centralizer _).mp (p.G.obj_mem_essImage W) U)
  · rw [x.a.common.globalFPDim,y.a.common.globalFPDim,z.a.common.globalFPDim,p.globalFPDim]

variable (f : ∀ X : Model L, SmallForm K X)

/-- The choice of small presentations defines an injective homomorphism. -/
def hom : WittGroup L →+ WittGroup K :=
  descend (fun X => classOf (f X).model) {
    equiv X Y t := of_equivalence ((f X).equiv (f Y) t).some
    add X Y Z p := ((f X).product (f Y) (f Z) p).some.add
    zero B _ _ := ((f (center L B)).a.zero).mp (center_zero L B) }

@[simp] theorem hom_classOf (X : Model L) : hom f (classOf X) = classOf (f X).model :=
  descend_classOf _ _ _

theorem hom_form : hom f (classOf X) = classOf x.model :=
  (hom_classOf f X).trans (of_equivalence ((f X).equiv x .refl).some)

theorem injective : Function.Injective (hom f) := by
  intro x y h
  obtain ⟨U,_,e⟩ := exists_anisotropic (x-y)
  apply sub_eq_zero.mp
  rw [← e, (f U).a.zero, ← hom_classOf f, e, map_sub,h,sub_self]

variable (e : K ≃+* algebraicClosure ℚ L)
    (he : BraidedBaseChange.scalarMap e = algebraMap K L)
include he in
theorem surjective : Function.Surjective (hom f) := by
  intro x
  obtain ⟨U,_,rfl⟩ := exists_anisotropic x
  obtain ⟨X,a,ha⟩ := exists_extension e he U
  exact ⟨classOf X, hom_form (X:=X) ⟨U,a,ha⟩ f⟩


/-- The explicit identification with the small Witt group. -/
def equivalence : WittGroup L ≃+ WittGroup K :=
  AddEquiv.ofBijective (hom f) ⟨injective f,surjective f e he⟩

end SmallForm

/-- An identification of Witt groups realized by change of scalars on
representatives. -/
structure Comparison (K : Type) (L M : Type*) [Field K] [Field L] [Field M]
    [IsAlgClosed L] [IsAlgClosed M] [CharZero L] [CharZero M]
    [Algebra K L] [Algebra K M] where
  equiv : WittGroup L ≃+ WittGroup M
  ordinary (X : Model L) : ∃ Y : Model M, Nonempty (BraidedScalarComparison K L M X.C Y.C) ∧
    fusionGlobalFPDim (C:=Y.C) M = fusionGlobalFPDim (C:=X.C) L ∧
    equiv (classOf X) = classOf Y

namespace SmallForm
variable [Algebra K L] (f : ∀ X : Model L, SmallForm K X)
    (e : K ≃+* algebraicClosure ℚ L) (he : BraidedBaseChange.scalarMap e = algebraMap K L)

def down : Comparison K L K where
  equiv := equivalence f e he
  ordinary X := ⟨(f X).model,⟨(f X).a.down (f X).field⟩,
    (f X).a.common.globalFPDim,hom_classOf f X⟩

def up : Comparison K K L where
  equiv := (equivalence f e he).symm
  ordinary U := by
    obtain ⟨X,a,ha⟩ := exists_extension e he U
    refine ⟨X,⟨a.up ha⟩,a.common.globalFPDim.symm,?_⟩
    exact (equivalence f e he).symm_apply_eq.mpr (hom_form (X:=X) ⟨U,a,ha⟩ f).symm

end SmallForm
end Witt
end CatLib

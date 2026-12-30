/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:01:13 +08:00
-/
module

public import CatLib.TensorCategory.BraidedLabels

/-! # Composition on classes of braided equivalences

Composition by a fixed equivalence bijects the sets of equivalence
classes. In particular, the set of classes with a given label action
can be compared to a kernel of autoequivalences.
-/

@[expose] public section
noncomputable section
namespace CatLib.LinearBraidedEquivalence
open CategoryTheory
set_option backward.isDefEq.respectTransparency false

/-- Linear braided equivalences modulo monoidal natural isomorphisms. -/
abbrev Classes (k : Type*) [Field k] (C D : Type*) [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] [BraidedCategory C] [BraidedCategory D]
    [Preadditive C] [Preadditive D] [Linear k C] [Linear k D] :=
  Quotient (setoid (k := k) (C := C) (D := D))

variable {k : Type*} [Field k] {C D A B : Type*}
    [Category* C] [Category* D] [Category* A] [Category* B]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory A] [MonoidalCategory B]
    [BraidedCategory C] [BraidedCategory D] [BraidedCategory A] [BraidedCategory B]
    [Preadditive C] [Preadditive D] [Preadditive A] [Preadditive B]
    [Linear k C] [Linear k D] [Linear k A] [Linear k B]

def classTrans (x : Classes k C D) (y : Classes k D A) : Classes k C A :=
  Quotient.map₂ trans (fun _ _ h _ _ j => Isomorphic.trans_comp h j) x y

theorem classTrans_labels (x : Classes k C D) (y : Classes k D A) (i : SimpleClass C) :
    classLabels (classTrans x y) i = classLabels y (classLabels x i) :=
  Quotient.inductionOn₂ x y fun F G => SimpleClass.equivOfEquivalence_trans F.equiv G.equiv i

theorem classTrans_assoc (x : Classes k C D) (y : Classes k D A) (z : Classes k A B) :
    classTrans (classTrans x y) z = classTrans x (classTrans y z) := by
  refine Quotient.inductionOn₃ x y z fun F G H => Quotient.sound ?_
  exact ⟨Functor.associator F.equiv.functor G.equiv.functor H.equiv.functor,
    inferInstanceAs (NatTrans.IsMonoidal
      (Functor.associator F.equiv.functor G.equiv.functor H.equiv.functor).hom)⟩

theorem classTrans_refl (x : Classes k C D) :
    classTrans x ⟦refl⟧ = x := by
  refine Quotient.inductionOn x fun F => Quotient.sound ?_
  exact ⟨F.equiv.functor.rightUnitor,
    inferInstanceAs (NatTrans.IsMonoidal F.equiv.functor.rightUnitor.hom)⟩

theorem refl_classTrans (x : Classes k C D) :
    classTrans ⟦refl⟧ x = x := by
  refine Quotient.inductionOn x fun F => Quotient.sound ?_
  exact ⟨F.equiv.functor.leftUnitor,
    inferInstanceAs (NatTrans.IsMonoidal F.equiv.functor.leftUnitor.hom)⟩

theorem classTrans_symm (F : LinearBraidedEquivalence k C D) :
    classTrans ⟦F⟧ ⟦F.symm⟧ = ⟦refl⟧ := by
  let := F.equiv.inverseMonoidal
  let : F.equiv.unitIso.hom.IsMonoidal := inferInstanceAs F.equiv.unit.IsMonoidal
  exact Quotient.sound ⟨F.equiv.unitIso.symm,
    inferInstanceAs (NatTrans.IsMonoidal F.equiv.unitIso.inv)⟩

theorem symm_classTrans (F : LinearBraidedEquivalence k C D) :
    classTrans ⟦F.symm⟧ ⟦F⟧ = ⟦refl⟧ := by
  let := F.equiv.inverseMonoidal
  exact Quotient.sound ⟨F.equiv.counitIso,
    inferInstanceAs (NatTrans.IsMonoidal F.equiv.counitIso.hom)⟩

theorem classTrans_bijective (x : Classes k C D) :
    Function.Bijective (classTrans (A := A) x) := by
  refine Quotient.inductionOn x fun F => ?_
  refine Function.bijective_iff_has_inverse.mpr ⟨classTrans ⟦F.symm⟧,?_,?_⟩
  · intro y
    rw [← classTrans_assoc,symm_classTrans,refl_classTrans]
  · intro y
    rw [← classTrans_assoc,classTrans_symm,refl_classTrans]

open BraidedAutEquivClass

/-- Classes of braided equivalences inducing a fixed label bijection. -/
abbrev LabelFiber (k : Type*) [Field k] {X Y : Type*} [Category* X] [Category* Y]
    [MonoidalCategory X] [MonoidalCategory Y] [BraidedCategory X] [BraidedCategory Y]
    [Preadditive X] [Preadditive Y] [Linear k X] [Linear k Y]
    (σ : SimpleClass X ≃ SimpleClass Y) :=
  {x : Classes k X Y // classLabels x = σ}

namespace LabelFiber

variable {σ : SimpleClass C ≃ SimpleClass D}

/-- Postcompose with any autoequivalence fixing every simple label. -/
instance : MulAction (simpleKernel k D) (LabelFiber k σ) where
  smul g x := ⟨classTrans x.val g.val,Equiv.ext fun i =>
    (classTrans_labels x.val g.val i).trans
      (((mem_simpleKernel g.val).mp g.property _).trans (Equiv.ext_iff.mp x.property i))⟩
  one_smul x := Subtype.ext (classTrans_refl x.val)
  mul_smul g h x := by
    have m (a b : BraidedAutEquivClass k D) : a * b = classTrans b a :=
      Quotient.inductionOn₂ a b fun _ _ => rfl
    exact Subtype.ext ((congrArg (classTrans x.val) (m g.val h.val)).trans
      (classTrans_assoc x.val h.val g.val).symm)

theorem smul_bijective (x : LabelFiber k σ) :
    Function.Bijective (fun g : simpleKernel k D => g • x) := by
  have h := classTrans_bijective (A := D) x.val
  constructor
  · exact fun _ _ e => Subtype.ext (h.1 (congrArg Subtype.val e))
  · intro y
    obtain ⟨g,f⟩ := h.2 y.val
    refine ⟨⟨g,(mem_simpleKernel g).mpr ?_⟩,Subtype.ext f⟩
    intro j
    obtain ⟨i,rfl⟩ := (classLabels x.val).surjective j
    exact (classTrans_labels x.val g i).symm.trans
      (Equiv.ext_iff.mp (congrArg classLabels f |>.trans (y.property.trans x.property.symm)) i)

instance : MulAction.IsPretransitive (simpleKernel k D) (LabelFiber k σ) where
  exists_smul_eq x := (smul_bijective x).surjective

instance : IsCancelSMul (simpleKernel k D) (LabelFiber k σ) where
  right_cancel' _ _ x h := (smul_bijective x).injective h

/-- Given one lift, every other one is obtained from it by exactly one
element of the kernel. This asserts no preferred lift. -/
def kernelEquiv (x : LabelFiber k σ) : simpleKernel k D ≃ LabelFiber k σ :=
  Equiv.ofBijective _ (smul_bijective x)

theorem kernelEquiv_apply (x : LabelFiber k σ) (g : simpleKernel k D) :
    kernelEquiv x g = g • x := rfl

theorem subsingleton_iff (h : Nonempty (LabelFiber k σ)) :
    Subsingleton (LabelFiber k σ) ↔ FaithfulSMul (BraidedAutEquivClass k D) (SimpleClass D) := by
  rw [faithfulSMul_iff]
  constructor
  · intro s a p
    let z : simpleKernel k D := ⟨a,(mem_simpleKernel a).mpr p⟩
    have q : z = 1 := (smul_bijective h.some).injective (s.elim _ _)
    exact congrArg Subtype.val q
  · intro s
    refine ⟨fun x y => ?_⟩
    obtain ⟨g,rfl⟩ := (smul_bijective x).surjective y
    have q : g = 1 := Subtype.ext (s g.val ((mem_simpleKernel g.val).mp g.property))
    rw [q]
    exact (one_smul _ _).symm

end LabelFiber
end CatLib.LinearBraidedEquivalence

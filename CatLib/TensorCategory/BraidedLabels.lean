/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 11:57:36 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.SimpleTransport
public import CatLib.CategoryTheory.Semisimple.SimpleClasses
public import CatLib.TensorCategory.BraidedAutoequivalence

/-! # Simple labels of braided equivalence classes

The action on simple objects is well defined before any assumptions of
semisimplicity or finiteness.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] [BraidedCategory C] [BraidedCategory D]
    [Preadditive C] [Preadditive D] [Linear k C] [Linear k D]

namespace LinearBraidedEquivalence

variable (k) in
/-- A braided structure on a linear equivalence gives a packaged equivalence. -/
def ofStructure [Limits.HasBinaryProducts C] (E : C ≌ D) [E.functor.Linear k] (b : E.functor.Braided) :
    LinearBraidedEquivalence k C D where
  equiv := E
  braided := b
  additive := E.functor.additive_of_preserves_binary_products

/-- The label bijection is independent of the representative of the
monoidal isomorphism class. -/
def classLabels : Quotient (setoid (k := k) (C := C) (D := D)) →
    (SimpleClass C ≃ SimpleClass D) :=
  Quotient.lift (fun F => SimpleClass.equivOfEquivalence F.equiv) (by
    rintro F G ⟨i,_⟩
    exact Equiv.ext fun a => SimpleClass.eq_of_iso
      (SimpleClass.mapRepIso F.equiv.functor a ≪≫ i.app _ ≪≫
        (SimpleClass.mapRepIso G.equiv.functor a).symm))

end LinearBraidedEquivalence

namespace BraidedAutEquivClass

def simplePerm (a : BraidedAutEquivClass k C) : Equiv.Perm (SimpleClass C) :=
  LinearBraidedEquivalence.classLabels a

instance : MulAction (BraidedAutEquivClass k C) (SimpleClass C) where
  smul a i := a.simplePerm i
  one_smul i := SimpleClass.of_rep i
  mul_smul a b i := by
    refine Quotient.inductionOn₂ a b ?_
    intro F G
    exact SimpleClass.equivOfEquivalence_trans G.equiv F.equiv i

@[simp] theorem of_smul_simple (F : LinearBraidedEquivalence k C C) (i : SimpleClass C) :
    of F • i = SimpleClass.equivOfEquivalence F.equiv i := rfl

/-- Braided autoequivalence classes fixing every simple isomorphism class. -/
abbrev simpleKernel (k : Type*) [Field k] (A : Type*) [Category* A]
    [MonoidalCategory A] [BraidedCategory A] [Preadditive A] [Linear k A] :=
  (MulAction.toPermHom (BraidedAutEquivClass k A) (SimpleClass A)).ker

theorem mem_simpleKernel (a : BraidedAutEquivClass k C) :
    a ∈ simpleKernel k C ↔ ∀ i : SimpleClass C, a • i = i :=
  MonoidHom.mem_ker.trans Equiv.ext_iff

end BraidedAutEquivClass
end CatLib

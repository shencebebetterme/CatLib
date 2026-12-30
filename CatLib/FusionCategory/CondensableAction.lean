/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:11:00 +08:00
-/
module

public import CatLib.FusionCategory.CondensableTwist
public import CatLib.CategoryTheory.Abelian.SimpleTransport
public import CatLib.TensorCategory.Ribbon.Autoequivalence
public import CatLib.TensorCategory.AlgebraAction

/-! # Braided autoequivalences act on simples and on étale algebras

Both actions descend through monoidal natural isomorphism. Their
compatibility is expressed by the multiplicity of a simple object
in the underlying object of a connected étale algebra.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory
open scoped CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] {C D A : Type*} [Category* C] [Category* D] [Category* A]
    [FusionCategory k C] [FusionCategory k D] [FusionCategory k A]
    [BraidedCategory C] [BraidedCategory D] [BraidedCategory A]

namespace LinearBraidedEquivalence

open CondensableAlgebraClass

@[simp] theorem toAlgebra_condensableClasses (F : LinearBraidedEquivalence k C D)
    (x : CondensableAlgebraClass k C) :
    toAlgebra (F.condensableClasses x) = F.algebraClasses (toAlgebra x) := by
  refine Quotient.inductionOn x ?_
  intro X
  exact (F.algebraClasses_of X.obj).symm

@[simp] theorem refl_condensableClasses (x : CondensableAlgebraClass k C) :
    (refl (k := k) (C := C)).condensableClasses x = x := by
  apply toAlgebra.injective
  rw [toAlgebra_condensableClasses, refl_algebraClasses]

@[simp] theorem trans_condensableClasses (F : LinearBraidedEquivalence k C D)
    (G : LinearBraidedEquivalence k D A) (x : CondensableAlgebraClass k C) :
    (F.trans G).condensableClasses x = G.condensableClasses (F.condensableClasses x) := by
  apply toAlgebra.injective
  simp only [toAlgebra_condensableClasses, trans_algebraClasses]

theorem Isomorphic.condensableClasses {F G : LinearBraidedEquivalence k C D}
    (h : F.Isomorphic G) : F.condensableClasses = G.condensableClasses := by
  apply OrderIso.ext
  funext x
  apply toAlgebra.injective
  simp only [toAlgebra_condensableClasses, h.algebraClasses]

end LinearBraidedEquivalence

namespace BraidedAutEquivClass

def simplePerm (a : BraidedAutEquivClass k C) : Equiv.Perm (SimpleClass C) :=
  Quotient.lift (fun F : LinearBraidedEquivalence k C C =>
    SimpleClass.equivOfEquivalence F.equiv) (by
      rintro F G ⟨e, _⟩
      exact Equiv.ext fun i => SimpleClass.eq_of_iso
        (SimpleClass.mapRepIso F.equiv.functor i ≪≫ e.app i.rep ≪≫
          (SimpleClass.mapRepIso G.equiv.functor i).symm)) a

instance : MulAction (BraidedAutEquivClass k C) (SimpleClass C) where
  smul a i := a.simplePerm i
  one_smul i := SimpleClass.of_rep i
  mul_smul a b i := by
    refine Quotient.inductionOn₂ a b ?_
    intro F G
    exact SimpleClass.equivOfEquivalence_trans G.equiv F.equiv i

@[simp] theorem of_smul_simple (F : LinearBraidedEquivalence k C C) (i : SimpleClass C) :
    of F • i = SimpleClass.equivOfEquivalence F.equiv i := rfl

def condensable (a : BraidedAutEquivClass k C) :
    CondensableAlgebraClass k C ≃o CondensableAlgebraClass k C :=
  Quotient.lift (fun F : LinearBraidedEquivalence k C C => F.condensableClasses)
    (fun _ _ h => LinearBraidedEquivalence.Isomorphic.condensableClasses h) a

instance : MulAction (BraidedAutEquivClass k C) (CondensableAlgebraClass k C) where
  smul a x := a.condensable x
  one_smul x := LinearBraidedEquivalence.refl_condensableClasses x
  mul_smul a b x := by
    refine Quotient.inductionOn₂ a b ?_
    intro F G
    exact G.trans_condensableClasses F x

@[simp] theorem of_smul_condensable (F : LinearBraidedEquivalence k C C)
    (x : CondensableAlgebraClass k C) :
    of F • x = F.condensableClasses x := rfl

@[simp] theorem smul_condensable_bot [IsAlgClosed k] (a : BraidedAutEquivClass k C) :
    a • (⊥ : CondensableAlgebraClass k C) = ⊥ := a.condensable.map_bot

theorem multiplicity_smul (a : BraidedAutEquivClass k C)
    (x : CondensableAlgebraClass k C) (i : SimpleClass C) :
    (a • x).multiplicity (a • i) = x.multiplicity i := by
  refine Quotient.inductionOn a ?_
  exact fun E => CondensableAlgebraClass.multiplicity_map E x i

open CondensableAlgebraClass

@[simp] theorem toAlgebra_smul (g : BraidedAutEquivClass k C)
    (x : CondensableAlgebraClass k C) : toAlgebra (g • x) = g • toAlgebra x := by
  refine Quotient.inductionOn g ?_
  exact fun F => F.toAlgebra_condensableClasses x

theorem stabilizer_toAlgebra (x : CondensableAlgebraClass k C) :
    MulAction.stabilizer (BraidedAutEquivClass k C) (toAlgebra x) =
      MulAction.stabilizer (BraidedAutEquivClass k C) x := by
  ext g
  rw [MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff, ← toAlgebra_smul,
    toAlgebra.injective.eq_iff]

@[simp] theorem mem_orbit_toAlgebra (x y : CondensableAlgebraClass k C) :
    toAlgebra y ∈ MulAction.orbit (BraidedAutEquivClass k C) (toAlgebra x) ↔
      y ∈ MulAction.orbit (BraidedAutEquivClass k C) x := by
  simp only [MulAction.mem_orbit_iff, ← toAlgebra_smul, toAlgebra.injective.eq_iff]

theorem mem_condensable_orbit (x y : CondensableAlgebraClass k C) :
    y ∈ MulAction.orbit (BraidedAutEquivClass k C) x ↔
      ∃ F : LinearBraidedEquivalence k C C, F.condensableClasses x = y := by
  rw [← mem_orbit_toAlgebra, mem_algebra_orbit]
  simp only [← LinearBraidedEquivalence.toAlgebra_condensableClasses, toAlgebra.injective.eq_iff]

theorem trivialTwist_smul (a : BraidedAutEquivClass k C) (x : CondensableAlgebraClass k C)
    (r : RibbonStructure C) : (a • x).TrivialTwist (a • r) ↔ x.TrivialTwist r := by
  refine Quotient.inductionOn a ?_
  intro F
  exact CondensableAlgebraClass.trivialTwist_map F (r := r) (s := of F • r)
    (RibbonStructure.map_equivOfBraided F.equiv r) x

end BraidedAutEquivClass

namespace LinearBraidedEquivalence
variable (E : LinearBraidedEquivalence k C D)

/-- Braided equivalences transport autoequivalence orbits of algebras by
conjugating the acting autoequivalence. -/
theorem condensable_orbit_iff (x y : CondensableAlgebraClass k C) :
    y ∈ MulAction.orbit (BraidedAutEquivClass k C) x ↔
      E.condensableClasses y ∈ MulAction.orbit (BraidedAutEquivClass k D)
        (E.condensableClasses x) := by
  rw [← BraidedAutEquivClass.mem_orbit_toAlgebra x y,
    ← BraidedAutEquivClass.mem_orbit_toAlgebra (E.condensableClasses x) (E.condensableClasses y),
    toAlgebra_condensableClasses, toAlgebra_condensableClasses,
    BraidedAutEquivClass.common_algebra_orbit, BraidedAutEquivClass.mem_algebra_orbit]

/-- The induced equivalence on braided autoequivalence orbits. -/
def condensableOrbits :
    MulAction.orbitRel.Quotient (BraidedAutEquivClass k C) (CondensableAlgebraClass k C) ≃
      MulAction.orbitRel.Quotient (BraidedAutEquivClass k D) (CondensableAlgebraClass k D) :=
  Quotient.congr E.condensableClasses.toEquiv (fun x y => E.condensable_orbit_iff y x)

end LinearBraidedEquivalence

namespace RibbonStructure
open BraidedAutEquivClass

variable (r : RibbonStructure C)

@[simp] theorem trivialTwist_smul (a : r.autoSubgroup k) (x : CondensableAlgebraClass k C) :
    (a • x).TrivialTwist r ↔ x.TrivialTwist r := by
  have h := a.val.trivialTwist_smul x r
  rwa [show a.val • r = r from a.property] at h

theorem mem_condensable_orbit (x y : CondensableAlgebraClass k C) :
    y ∈ MulAction.orbit (r.autoSubgroup k) x ↔
      ∃ F : LinearBraidedEquivalence k C C, TensorCategory.PreservesTwist F.equiv.functor r.θ r.θ ∧
        F.condensableClasses x = y := by
  rw [MulAction.mem_orbit_iff]
  refine ⟨?_, fun ⟨F, t, h⟩ => ⟨⟨of F, (r.of_mem_autoSubgroup F).mpr t⟩, h⟩⟩
  rintro ⟨⟨a, t⟩, h⟩
  change a • x = y at h
  revert t h
  refine Quotient.inductionOn a ?_
  exact fun F t h => ⟨F, (r.of_mem_autoSubgroup F).mp t, h⟩

end RibbonStructure
end CatLib

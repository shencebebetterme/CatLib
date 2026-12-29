/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:23:55 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.IsingGenerator
public import CatLib.FusionCategory.SuperWitt.LiftTransport

/-!
# The kernel of superization in characteristic zero

Compare the map to the super-Witt group with its complex realization.
The entire kernel and each fiber are determined over the initial field.
In particular all sixteen lifts of a class are represented by minimal
extensions of any chosen model of that class.

The kernel theorem follows quantum-topology 4934c65, R0765, copyright
2026 Anthropic PBC, Apache-2.0.
-/

@[expose] public section
noncomputable section
namespace CatLib.SuperWitt
open CategoryTheory MonoidalCategory Witt.ChangeField
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

/-- In the complex case the fiber theorem realizes each lift by a
minimal extension of the chosen model. -/
theorem realizesFibers_complex : RealizesFibers ℂ := by
  intro B a t
  obtain ⟨V,⟨j,hj⟩,eq⟩ := (baseChange_eq_classOf_iff B a).mp t
  exact ⟨V,j,hj,eq⟩

variable (k : Type) [Field k] [IsAlgClosed k] [CharZero k]

private theorem smallField :
    RealizesFibers k ∧ (baseChange k).ker = Witt.isingSubgroup k := by
  let K := algebraicClosure ℚ k
  let e : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let := e.toRingHom.toAlgebra
  let f (X : Model k) : Realization K ℂ X := (Realization.exists_algebraic X).some
  let g : Witt.Comparison K k ℂ := Realization.ordinaryComparison
  let u : Witt.Comparison K ℂ k := Realization.ordinaryComparison
  refine ⟨RealizesFibers.transfer g u rfl f realizesFibers_complex,?_⟩
  apply AddSubgroup.map_injective (f:=g.equiv.toAddMonoidHom) g.equiv.injective
  exact (map_ker g u rfl f realizesFibers_complex).trans
    (Fermionic.kernel_eq_isingSubgroup.trans (map_isingSubgroup K k ℂ).symm)

section
variable {K : Type} {L : Type*} [Field K] [Field L] [IsAlgClosed K] [IsAlgClosed L]
    [CharZero K] [CharZero L] [Algebra K L] (f : ∀ X : Witt.Model L, Witt.SmallForm K X)
    (e : K ≃+* algebraicClosure ℚ L) (he : BraidedBaseChange.scalarMap e = algebraMap K L)

open Witt.SmallForm in
include he in
theorem map_ising_of_descent :
    (Witt.isingSubgroup L).map (hom f) = Witt.isingSubgroup K := by
  apply le_antisymm
  · rw [AddSubgroup.map_le_iff_le_comap,Witt.isingSubgroup,AddSubgroup.closure_le]
    rintro _ ⟨X,d,np,rfl⟩
    exact AddSubgroup.subset_closure ⟨(f X).model,
      (f X).a.common.globalFPDim.trans d,mt ((f X).a.pointed (X:=(f X).model) (Y:=X)).mpr np,(hom_classOf f X).symm⟩
  · rw [Witt.isingSubgroup,AddSubgroup.closure_le]
    rintro _ ⟨Y,d,np,rfl⟩
    obtain ⟨X,a,h⟩ := exists_extension e he Y
    exact ⟨Witt.classOf X,AddSubgroup.subset_closure
      ⟨X,a.common.globalFPDim.symm.trans d,mt (a.pointed (X:=Y) (Y:=X)).mp np,rfl⟩,
      hom_form (X:=X) ⟨Y,a,h⟩ f⟩

end

variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]

/-- A single choice of a small algebraic field identifies the full fibers
and the kernel, in every universe of coefficients. -/
private theorem descent :
    RealizesFibers k ∧ (baseChange k).ker = Witt.isingSubgroup k ∧
    Nonempty ((baseChange k).ker ≃+ ZMod 16) := by
  obtain ⟨K,b,c,d,⟨e⟩⟩ := BraidedBaseChange.exists_small_field k
  let := (BraidedBaseChange.scalarMap e).toAlgebra
  let f (X : Witt.Model k) : Witt.SmallForm K X := (Witt.SmallForm.exists_form e rfl X).some
  let s (X : Model k) : Realization K K X := (Realization.exists_descent e rfl X).some
  let g := Witt.SmallForm.down f e rfl
  let u := Witt.SmallForm.up f e rfl
  obtain ⟨l,h⟩ := smallField K
  have eq := (map_ker g u rfl s l).trans h
  refine ⟨RealizesFibers.transfer g u rfl s l,?_,?_⟩
  · apply AddSubgroup.map_injective (f:=g.equiv.toAddMonoidHom) g.equiv.injective
    exact eq.trans (map_ising_of_descent f e rfl).symm
  · let i := (baseChange k).ker.equivMapOfInjective g.equiv.toAddMonoidHom g.equiv.injective
    obtain ⟨q⟩ := Witt.ising_cyclic K
    refine ⟨i.trans ?_⟩
    rw [eq]
    exact q

theorem kernel_eq_isingSubgroup : (baseChange k).ker = Witt.isingSubgroup k :=
  (descent k).2.1

theorem cyclic_ker : Nonempty ((baseChange k).ker ≃+ ZMod 16) := (descent k).2.2

theorem isAddCyclic_ker : IsAddCyclic (baseChange k).ker := by
  obtain ⟨e⟩ := cyclic_ker k
  exact isAddCyclic_of_surjective e.symm e.symm.surjective

theorem card_ker_over : Nat.card (baseChange k).ker = 16 := by
  obtain ⟨e⟩ := cyclic_ker k
  rw [Nat.card_congr e.toEquiv,Nat.card_eq_fintype_card,ZMod.card]

variable {k}

theorem card_fiber_over (s : SuperWittGroup k) :
    Nat.card {x : WittGroup k // baseChange k x = s} = 16 := by
  obtain ⟨x,rfl⟩ := baseChange_surjective_over s
  exact (Nat.card_congr ((baseChange k).fiberEquivKer x)).trans (card_ker_over k)

/-- Every class over the fixed super-Witt model is attained by an actual
minimal extension of that very model. -/
theorem baseChange_eq_classOf_iff_over (B : Model k) (a : WittGroup k) :
    baseChange k a = classOf B ↔
      ∃ (U : Witt.Model k) (i : LinearBraidedEmbedding k B.C U.C),
        IsMinimalExtension B U i ∧ Witt.classOf U = a := by
  refine ⟨(descent k).1 B a,?_⟩
  rintro ⟨U,i,hi,rfl⟩
  exact baseChange_of_minimalExtension i hi

variable (k)

/-- Superization identifies the super-Witt group with the quotient by Ising. -/
def quotientEquivOver : WittGroup k ⧸ Witt.isingSubgroup k ≃+ SuperWittGroup k :=
  (QuotientAddGroup.quotientAddEquivOfEq (kernel_eq_isingSubgroup k).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _ baseChange_surjective_over)

@[simp] theorem quotientEquivOver_mk (x : WittGroup k) :
    quotientEquivOver k x = baseChange k x := rfl

variable {k}

/-- The generator may be any Ising category with independent universes
of coefficients, objects and morphisms. -/
theorem kernel_generated_by_ising {C : Type*} [Category* C] [BraidedFusionCategory k C]
    (dim : fusionGlobalFPDim (C := C) k = 4) (np : ¬ IsPointedTensorCategory (C := C)) :
    IsMugerNondegenerate C ∧ ∃ X : Witt.Model k, Nonempty (LinearBraidedEquivalence k C X.C) ∧
      (baseChange k).ker = AddSubgroup.zmultiples (Witt.classOf X) := by
  obtain ⟨K,b,c,d,⟨e⟩⟩ := BraidedBaseChange.exists_small_field k
  let := (BraidedBaseChange.scalarMap e).toAlgebra
  let f (U : Witt.Model k) : Witt.SmallForm K U := (Witt.SmallForm.exists_form e rfl U).some
  obtain ⟨D,cat,fus,⟨i⟩⟩ := BraidedFusionCategory.exists_standard_model k C
  obtain ⟨B,cat',fus',a,h⟩ := BraidedBaseChange.exists_descent e D
  have p := a.common
  have db := p.globalFPDim.trans ((fusionGlobalFPDim_equivalence k i.equiv).trans dim)
  have n : ¬ IsPointedTensorCategory (C:=B) := by
    let := SimpleClass.fintype K B
    let := SimpleClass.fintype k C
    rw [pointed_iff_globalFPDim_eq_rank K,db,
      Fintype.card_congr (a.labels.trans (SimpleClass.equivOfEquivalence i.equiv))]
    rwa [pointed_iff_globalFPDim_eq_rank k,dim] at np
  have nd := FusionGrading.nondegenerate_of_four_nonpointed K db n
  let U := Witt.ofCategory K B nd
  let X := Witt.ofCategory k D (p.nondegenerate_iff.mp nd)
  refine ⟨IsMugerNondegenerate.of_equivalence i.equiv.functor X.nd,X,⟨i.symm⟩,?_⟩
  rw [kernel_eq_isingSubgroup]
  let g := Witt.SmallForm.hom f
  apply AddSubgroup.map_injective (f:=g) (Witt.SmallForm.injective f)
  rw [map_ising_of_descent f e rfl,AddMonoidHom.map_zmultiples,
    Witt.SmallForm.hom_form (X:=X) ⟨U,a,h⟩ f]
  exact U.ising_generator db n

section Comparison
variable {L M : Type*} [Field L] [Field M] [IsAlgClosed L] [IsAlgClosed M]
    [CharZero L] [CharZero M] (e : WittGroup L ≃+ WittGroup M)
    (h : (Witt.isingSubgroup L).map e.toAddMonoidHom = Witt.isingSubgroup M)

/-- An ordinary Witt equivalence identifying the Ising subgroups determines
the induced equivalence of super-Witt groups. -/
def ofWittEquiv : SuperWittGroup L ≃+ SuperWittGroup M :=
  (quotientEquivOver L).symm.trans
    ((QuotientAddGroup.congr _ _ e h).trans (quotientEquivOver M))

@[simp] theorem ofWittEquiv_baseChange (a : WittGroup L) :
    ofWittEquiv e h (baseChange L a) = baseChange M (e a) := by
  rw [← quotientEquivOver_mk,ofWittEquiv,AddEquiv.trans_apply,AddEquiv.symm_apply_apply]
  rfl

end Comparison

namespace ChangeField
variable (K L M : Type) [Field K] [Field L] [Field M] [IsAlgClosed K] [IsAlgClosed L]
    [IsAlgClosed M] [CharZero K] [CharZero L] [CharZero M] [Algebra K L] [Algebra K M]

/-- The Witt equivalence for two fixed embeddings induces an equivalence
of super-Witt groups, with no choice of models in its definition. -/
def transport : SuperWittGroup L ≃+ SuperWittGroup M :=
  ofWittEquiv (Witt.ChangeField.transport K L M) (map_isingSubgroup K L M)

@[simp] theorem transport_baseChange (a : WittGroup L) :
    transport K L M (baseChange L a) =
      baseChange M (Witt.ChangeField.transport K L M a) :=
  ofWittEquiv_baseChange _ _ _

variable {K L M}

/-- On a specified category the equivalence agrees with every realization,
even if no realization of any other category has been chosen. -/
theorem transport_classOf {X : Model L} (x : Realization K M X) :
    transport K L M (classOf X) = classOf x.model := by
  obtain ⟨U,i,hi⟩ := X.exists_minimalExtension_over
  obtain ⟨V,j,hj,e⟩ := x.minimal Realization.ordinaryComparison i hi
  change Witt.ChangeField.transport K L M (Witt.classOf U) = Witt.classOf V at e
  rw [← baseChange_of_minimalExtension i hi,transport_baseChange,e,
    baseChange_of_minimalExtension j hj]

end ChangeField
end CatLib.SuperWitt

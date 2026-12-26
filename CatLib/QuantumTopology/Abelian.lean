/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 12:20:33 +08:00
-/
module

public import CatLib.TensorCategory.Semisimple.FusionConstructors
public import Canon.Lemmas.TensorCat.SimpleClass

/-! # Comparing the two presentations of a finite abelian category

Keep the given additive operations when using an existential abelian
structure. Relate simple objects via their isomorphism classes, independently
of the choices of representatives in the skeleton and the quotient.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumTopology
open CategoryTheory Limits

variable {C : Type*} [Category* C]

section Labels
variable (C) [HasZeroMorphisms C]

/-- The quotient of simple objects and the skeleton of the subcategory of
simple objects have the same labels. -/
def labels : SimpleClass C ≃ TensorCat.SimpleClass C where
  toFun i := TensorCat.SimpleClass.mk i.rep
  invFun j := SimpleClass.of j.out
  left_inv i := (SimpleClass.of_eq_iff.mpr
    (TensorCat.SimpleClass.nonempty_out_mk_iso i.rep)).trans (SimpleClass.of_rep i)
  right_inv j := ((TensorCat.SimpleClass.mk_eq_mk_iff _ _).mpr
    ⟨SimpleClass.repOfIso j.out⟩).trans (TensorCat.SimpleClass.mk_out j)

def labelIso (i : SimpleClass C) : ((labels C) i).out ≅ i.rep :=
  (TensorCat.SimpleClass.nonempty_out_mk_iso i.rep).some

end Labels

/-- Use exactly the specified preadditive structure, including its zero morphisms. -/
abbrev abelian (p : Preadditive C) (h : ∃ a : Abelian C, a.toPreadditive = p) : Abelian C where
  toPreadditive := p
  toIsNormalMonoCategory := by obtain ⟨a, rfl⟩ := h; exact a.toIsNormalMonoCategory
  toIsNormalEpiCategory := by obtain ⟨a, rfl⟩ := h; exact a.toIsNormalEpiCategory
  has_finite_products := h.choose.has_finite_products
  has_kernels := by obtain ⟨a, rfl⟩ := h; exact a.has_kernels
  has_cokernels := by obtain ⟨a, rfl⟩ := h; exact a.has_cokernels

variable [Abelian C]

private theorem finiteLength_of_series {X : C} (s : ObjectCompositionSeries X) :
    TensorCat.HasFiniteLength X := by
  induction s with
  | zero h => exact .zero _ h
  | snoc S h simple _ ih => exact .step S.f S.g S.zero h.mono_f ⟨h.gIsCokernel⟩ ih simple

/-- Local finiteness alone supplies finite-length objects and homs,
including in categories with infinitely many simple classes. -/
theorem locallyFinite (k : Type*) [Field k] [Linear k C] [LocallyFinite k C] :
    TensorCat.IsLocallyFinite k C where
  abelian := ⟨inferInstance, rfl⟩
  finite_hom := LocallyFinite.hom_finite (k := k)
  hasFiniteLength X := (LocallyFinite.finite_length (k := k) X).elim finiteLength_of_series

theorem finiteAbelian (k : Type*) [Field k] [Linear k C] [FiniteAbelianCategory k C] :
    TensorCat.IsFiniteAbelian k C where
  toIsLocallyFinite := locallyFinite (C := C) k
  enoughProjectives := inferInstance
  finite_simples := by
    let := SimpleClass.fintype k C
    let e := (Fintype.equivFin (SimpleClass C)).symm
    refine ⟨_,fun i => (e i).rep,fun _ => inferInstance,fun X hX => ?_⟩
    obtain ⟨i,hi⟩ := e.surjective (SimpleClass.of X)
    exact ⟨i,⟨by change X ≅ (e i).rep; rw [hi]; exact (SimpleClass.repOfIso X).symm⟩⟩

end CatLib.QuantumTopology

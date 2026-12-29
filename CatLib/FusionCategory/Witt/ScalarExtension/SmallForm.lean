/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:39:50 +08:00
-/
module

public import CatLib.FusionCategory.Witt.ScalarExtension.Algebraic
public import CatLib.FusionCategory.Finiteness.BaseChangeModels
public import CatLib.FusionCategory.BraidedResize

/-!
# Descent to a small algebraically closed field

Reindex the algebraic closure of the prime field to the bottom universe.
A single ring isomorphism is fixed throughout, so the forms of all objects
and functors can be compared using the very same scalar map.

Part of quantum-topology 4934c65, R0765, copyright 2026 Anthropic PBC,
Apache-2.0.
-/

@[expose] public section
noncomputable section
namespace CatLib.BraidedBaseChange
open CategoryTheory MonoidalCategory Semisimple DeligneTensorProduct
open scoped Classical ScalarExtension
attribute [local instance] Abelian.hasFiniteBiproducts ScalarExtension.linear
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4000
universe u
variable {K : Type} {L : Type u} [Field K] [Field L] [IsAlgClosed K] [IsAlgClosed L]
    [CharZero K] [CharZero L]
local notation "A" => algebraicClosure ℚ L

omit [IsAlgClosed K] [CharZero K] [IsAlgClosed L] in
def scalarMap (e : K ≃+* (A)) : K →+* L := (algebraMap (A) L).comp e.toRingHom

theorem exists_small_field (L : Type u) [Field L] [IsAlgClosed L] [CharZero L] :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K),
      Nonempty (K ≃+* algebraicClosure ℚ L) := by
  let : Countable (algebraicClosure ℚ L) := by
    change Set.Countable (algebraicClosure ℚ L : Set L)
    exact (Algebraic.countable ℚ L).mono fun _ h => mem_algebraicClosure_iff.mp h
  exact FusionCategory.exists_small_fieldEquiv _


omit [IsAlgClosed K] [CharZero K] in
/-- Descend an arbitrary braided model to a small one. -/
theorem exists_descent (e : K ≃+* algebraicClosure ℚ L) (C : Type (u+1)) [Category.{u} C] [BraidedFusionCategory L C] :
    ∃ (B : Type 1) (_ : Category.{0} B) (_ : BraidedFusionCategory K B)
      (a : BraidedBaseChange K L B C), a.field = scalarMap e := by
  obtain ⟨P⟩ := MultifusionCategory.exists_algebraic_coordinates L C
  have h := Witt.ChangeField.algebraic P
  let D := Framed (A) C
  let := FiniteAbelianCategory.finite_simples (k:=L) (C:=C)
  let := h.braidedFusion
  let := h.toDefinedOver.forgetMonoidal
  let J := Framed.forget (A) C
  let s := Framed.scalarExtension (A) C
  let : J.EssSurj := s.essSurj
  let : J.Braided := {
    braided := fun V W => by
      change 𝟙 _ ≫ (β_ V.obj W.obj).hom = (β_ _ _).hom ≫ 𝟙 _
      rw [Category.id_comp,Category.comp_id] }
  let j : BraidedBaseChange (A) L D C :=
    { field := algebraMap (A) L, F := J, map_smul := s.map_smul, finrank := Framed.finrank }
  obtain ⟨⟨a,eq⟩,_⟩ := reindex e D
  let br : BraidedCategory D := inferInstance
  let := FusionCategory.reindexField (A) D e
  let := BraidedFusionCategory.ofExisting K D
  obtain ⟨B,c,b,⟨i⟩⟩ := BraidedFusionCategory.exists_standard_model K D
  refine ⟨B,c,b,((ofEquiv i).trans a).trans j,?_⟩
  change (algebraMap (A) L).comp (a.field.comp (RingHom.id K)) = _
  rw [eq]
  rfl

omit [IsAlgClosed K] [CharZero K] in
/-- Extend a small model into the required universes of the large field. -/
theorem exists_extension (e : K ≃+* algebraicClosure ℚ L) (B : Type 1) [Category.{0} B] [BraidedFusionCategory K B] :
    ∃ (C : Type (u+1)) (_ : Category.{u} C) (_ : BraidedFusionCategory L C)
      (a : BraidedBaseChange K L B C), a.field = scalarMap e := by
  obtain ⟨_,⟨a,eq⟩⟩ := reindex e.symm B
  let := FusionCategory.reindexField K B e.symm
  let := BraidedFusionCategory.ofExisting (A) B
  obtain ⟨D,c,b,⟨i⟩⟩ := BraidedFusionCategory.exists_standard_model (A) B
  let d := SchurGenerators.ofFullyFaithful (A) (𝟭 D) (Functor.FullyFaithful.id _)
    (fun j => (labelEquiv (A) D j).rep) (labelEquiv (A) D) (fun _ => Iso.refl _)
    (split_of_isAlgClosed D (A)) (IsMultifusionCategory.semisimple (k:=(A)))
  let := ScalarExtension.fusion L d
  let := BraidedFusionCategory.ofExisting L (ScalarExtension (A) L D)
  let j : BraidedBaseChange (A) L D (ScalarExtension (A) L D) :=
    { field := algebraMap (A) L, F := ScalarExtension.of (A) L D
      map_smul := ScalarExtension.of_smul (A) L D
      finrank := fun U V => (ScalarExtension.finrank (K:=(A)) L U V).symm }
  refine ⟨_,inferInstance,inferInstance,(a.trans (ofEquiv i.symm)).trans j,?_⟩
  change (algebraMap (A) L).comp ((RingHom.id (A)).comp a.field) = _
  rw [eq]
  rfl

end CatLib.BraidedBaseChange

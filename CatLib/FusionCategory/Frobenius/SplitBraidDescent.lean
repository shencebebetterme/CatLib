/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 02:32:35 +08:00
-/
module
public import CatLib.FusionCategory.Frobenius.BraidFieldLattice
public import CatLib.FusionCategory.Frobenius.NumberBraidModel
public import CatLib.FusionCategory.Frobenius.BraidedField

/-! # One split number field form for all colors in arbitrary universes

We use a small common form before descending the finitely many tensor
and crossing coordinates. The split category is small even when the
original category and its field of coefficients are large.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Fields
open CategoryTheory MonoidalCategory FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

open ArtinBraid Representation Limits
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option synthInstance.maxSize 4096

open Semisimple AlgebraicFrame ColoredBraid
open scoped TensorProduct

variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]
  (C : Type*) [Category* C] [BraidedFusionCategory k C]

theorem exists_braided_model :
    ∃ (R : Type) (_ : Field R) (_ : NumberField R) (_ : Algebra R k),
      Nonempty (BraidedModel R k C) := by
  obtain ⟨D,_,_,⟨m⟩⟩ := BraidedFusionCategory.exists_complex_form k C
  obtain ⟨P⟩ := MultifusionCategory.exists_algebraic_coordinates m.K m.B
  obtain ⟨T,h⟩ := (eventually_braided_coordinates P).exists
  let R := fieldOfScalars T
  let := FiniteAbelianCategory.finite_simples (k := m.K) (C := m.B)
  let := h.braidedFusion
  let := h.toDefinedOver.forgetMonoidal
  let J := Framed.forget R m.B
  let : J.Braided := {
    braided X Y := by
      change 𝟙 _ ≫ (β_ X.obj Y.obj).hom = (β_ X.obj Y.obj).hom ≫ 𝟙 _
      rw [Category.id_comp,Category.comp_id] }
  exact ⟨R,inferInstance,numberField_fieldOfScalars T,
    model_of_extension m.left J (Framed.scalarExtension R m.B) (Framed.split R m.B)⟩

namespace BraidedModel
variable {k C} {R : Type} [Field R] [Algebra R k] (M : BraidedModel R k C)
    {I : Type*} {n : ℕ} (w : Fin n → I) (A : I → C) [HasBiproduct A] (S : C)

omit [IsAlgClosed k] [CharZero k] in
theorem word (F : I → M.D) [HasBiproduct F] (T : M.D)
    (u : ∀ i, A i ≅ M.J.obj (F i)) (t : S ≅ M.J.obj T) :
    Realizes (multiplicityAction w R F T) (multiplicityAction w k A S) := by
  obtain ⟨E,hE⟩ := M.hom T (ColoredBraid.word F w)
  let e := E ≪≫ₗ Linear.homCongr k t.symm (wordIso u w).symm
  refine ⟨e,?_⟩
  intro b x
  have app (v : T ⟶ ColoredBraid.word F w) :
      e (1 ⊗ₜ[R] v) = t.hom ≫ M.J.map v ≫ (wordIso u w).inv := by
    change (t.hom ≫ E _) ≫ _ = _
    rw [hE,Category.assoc,Iso.symm_hom]
  have comm (v : T ⟶ ColoredBraid.word F w) :
      e (1 ⊗ₜ[R] (multiplicityAction w R F T b v)) =
        multiplicityAction w k A S b (e (1 ⊗ₜ[R] v)) := by
    rw [app,app]
    change t.hom ≫ M.J.map (v ≫ coloredMove F w b) ≫ _ = (_ ≫ _ ≫ _) ≫ coloredMove A w b
    apply (cancel_mono (wordIso u w).hom).mp
    rw [Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id,
      Category.assoc,Category.assoc,Category.assoc,← wordIso_intertwines u b,
      Iso.inv_hom_id_assoc,Functor.map_comp]
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul z v =>
    rw [show z ⊗ₜ[R] v = z • (1 ⊗ₜ[R] v) by rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]]
    simp only [map_smul,LinearMap.baseChange_tmul,comm]

omit [IsAlgClosed k] [CharZero k] in
theorem lift [Finite I] :
    ∃ (F : I → M.D) (_ : HasBiproduct F) (T : M.D),
      Realizes (multiplicityAction w R F T) (multiplicityAction w k A S) := by
  let F := M.J.objPreimage ∘ A
  exact ⟨F,inferInstance,M.J.objPreimage S,
    M.word w A S F _ (fun i => (M.J.objObjPreimageIso (A i)).symm)
      (M.J.objObjPreimageIso S).symm⟩

end BraidedModel
end CatLib.Frobenius.Fields

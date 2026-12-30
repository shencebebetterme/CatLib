/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 14:31:39 +08:00
-/
module

public import CatLib.Modular.DataTransport
public import CatLib.Modular.MarkingConditions
public import CatLib.TensorCategory.Semisimple.MarkingTransport
public import CatLib.TensorCategory.BraidedLabels

/-! # Transport of labelled realizations of modular data

The Grothendieck-ring map transports the integral marking. The same
bijection of simples transports the categorical ribbon matrices. The
transport itself never recovers integral coefficients from scalar
identities. The raw matrix criterion applies over algebraically closed
fields of arbitrary characteristic.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable {k I : Type*} [Field k] [IsAlgClosed k] {C B : Type*} [Category* C] [Category* B]

/-- The raw matrix tests are invariant under relabelling by a linear
braided equivalence. The proposed matrix need not be nonsingular. -/
theorem RibbonMatrixConditions.transport [FusionCategory k C] [FusionCategory k B]
    [BraidedCategory C] [BraidedCategory B] [Fintype I] {e : I ≃ SimpleClass C}
    {u : I} {S : Matrix I I k} {τ : I → kˣ}
    (h : RibbonMatrixConditions e u S τ) (E : C ≌ B)
    [E.functor.Linear k] [E.functor.Braided] :
    RibbonMatrixConditions (e.trans (SimpleClass.equivOfEquivalence E)) u S τ := by
  let := BraidedFusionCategory.ofExisting k C
  let := BraidedFusionCategory.ofExisting k B
  let F := LinearBraidedEquivalence.ofStructure k E inferInstance
  obtain ⟨hu, hs, ht⟩ := (ModularDataEquiv.transport F h.ribbon).transport_entries
    (p := e) (τ := fun i => (τ i : k)) h.unit h.entries h.twist
  exact of_entries (RibbonStructure.equivOfBraided E h.ribbon) hu hs ht

namespace ModularDatum

variable [BraidedFusionCategory k C] [BraidedFusionCategory k B]
    [Fintype I] [DecidableEq I] {D : ModularDatum k I}

namespace Categorification
variable (Q : D.Categorification C) (E : C ≌ B) [E.functor.Linear k] [E.functor.Braided]

/-- The transported realization has the pushed-forward ring identification
and the ribbon structure pulled back by the inverse equivalence. -/
def transport : D.Categorification B := by
  let F := LinearBraidedEquivalence.ofStructure k E inferInstance
  let a := ModularDataEquiv.transport F Q.ribbon
  exact D.categorificationOfMarkedMatrices (Q.toCategorification.transport E)
    (RibbonStructure.equivOfBraided E Q.ribbon)
    (fun i j => (a.entry _ _).symm.trans (Q.sMatrix_eq i j))
    (fun i => (a.twist _).symm.trans (Q.twistScalar_eq i))

@[simp] theorem transport_indices :
    (Q.transport E).indices = Q.indices.trans (SimpleClass.equivOfEquivalence E) := rfl

@[simp] theorem transport_ribbon :
    (Q.transport E).ribbon = RibbonStructure.equivOfBraided E Q.ribbon := rfl

@[simp] theorem transport_toCategorification :
    (Q.transport E).toCategorification = Q.toCategorification.transport E := rfl

/-- Recognition on the target with a prescribed numbering. -/
theorem markingConditions_transport {f : I ≃ SimpleClass B}
    (he : Q.indices.trans (SimpleClass.equivOfEquivalence E) = f) : D.MarkingConditions f := by
  subst f
  exact (Q.transport E).markingConditions

/-- The labelled realizations on both sides are in canonical bijection. -/
def equivOfBraided : D.Categorification C ≃ D.Categorification B := by
  let F := LinearBraidedEquivalence.ofStructure k E inferInstance
  exact
    { toFun P := P.transport E
      invFun P := P.transport F.symm.equiv
      left_inv P := ext_indices (Equiv.ext fun i =>
        (SimpleClass.equivOfEquivalence E).symm_apply_apply (P.indices i))
      right_inv P := ext_indices (Equiv.ext fun i =>
        (SimpleClass.equivOfEquivalence E).apply_symm_apply (P.indices i)) }

theorem transport_trans {A : Type*} [Category* A] [BraidedFusionCategory k A]
    (F : B ≌ A) [F.functor.Linear k] [F.functor.Braided] :
    letI : (E.trans F).functor.Braided := inferInstanceAs (E.functor ⋙ F.functor).Braided
    letI : (E.trans F).functor.Linear k := inferInstanceAs ((E.functor ⋙ F.functor).Linear k)
    Q.transport (E.trans F) = (Q.transport E).transport F := by
  apply ext_indices
  exact Equiv.ext fun i => SimpleClass.equivOfEquivalence_trans E F (Q.indices i)

end Categorification

/-- Transport all three tests, including the integral coefficients. -/
theorem MarkingConditions.transport {e : I ≃ SimpleClass C} (h : D.MarkingConditions e)
    (E : C ≌ B) [E.functor.Linear k] [E.functor.Braided] :
    D.MarkingConditions (e.trans (SimpleClass.equivOfEquivalence E)) :=
  h.categorification.markingConditions_transport E rfl

end ModularDatum
end CatLib

/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 01:57:22 +08:00
-/
module
public import CatLib.FusionCategory.Frobenius.RecouplingDivisibility
public import CatLib.FusionCategory.Finiteness.CountableForm

/-! # The intrinsic square over an arbitrary algebraically closed field

After passage to the standard model, algebraic tensor coordinates give
a category over the relative algebraic closure of the prime field. We
keep the linear action on scalars when shrinking this countable field.
The two comparisons of the norms therefore do not require an embedding
of the original field into the complex numbers.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Fields
open CategoryTheory MonoidalCategory FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1850000


open Semisimple AlgebraicFrame

universe u

theorem of_complex
    (h : ∀ (A : Type 1) [Category.{0} A] [FusionCategory ℂ A], NormDivisibility ℂ A)
    (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (C : Type*) [Category* C] [FusionCategory k C] : NormDivisibility k C := by
  obtain ⟨M, cat, fus, E, lin, ⟨mon⟩⟩ := FusionCategory.exists_standard_model k C
  apply (equivalence_iff E).mp
  obtain ⟨P⟩ := MultifusionCategory.exists_algebraic_coordinates k M
  let K := algebraicClosure ℚ k
  let : IsAlgClosed K := IsAlgClosure.isAlgClosed ℚ
  let : Countable K := by
    change Set.Countable (algebraicClosure ℚ k : Set k)
    exact (Algebraic.countable ℚ k).mono fun _ a => mem_algebraicClosure_iff.mp a
  let d := P.definedOver_algebraicClosure
  let := d.fusion
  let := d.forgetMonoidal
  obtain ⟨a, iso⟩ := d.exists_labelIso
  obtain ⟨L, field, zero, closed, ⟨f⟩⟩ := FusionCategory.exists_small_fieldEquiv K
  let := FusionCategory.reindexField K (Framed K M) f
  let g := (algebraMap K k).comp f.toRingHom
  let F := Framed.forget K M
  have labels (i : SimpleClass (Framed K M)) : Nonempty ((a.symm i).rep ≅ F.obj i.rep) := by
    obtain ⟨j, rfl⟩ := a.surjective i
    rw [a.symm_apply_apply]
    exact ⟨F.mapIso (iso j).some.symm⟩
  exact (monoidal_iff g F (fun _ => rfl) a.symm labels).mpr
    (resized_of_complex h L (Framed K M))

end CatLib.Frobenius.Fields

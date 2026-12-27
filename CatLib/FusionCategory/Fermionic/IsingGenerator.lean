/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:43:34 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.IsingNondegenerate
public import CatLib.FusionCategory.Finiteness.PointedRank
public import CatLib.FusionCategory.Grading.FaithfulDeequivariantization
public import CatLib.FusionCategory.Resize
public import CatLib.FusionCategory.Fermionic.WeakGeneration
public import CatLib.FusionCategory.Witt.ScalarExtension.Transport
public import CatLib.FusionCategory.ModularExtension.Minimal.ByCharge

/-!
# Every Ising category generates the same order-sixteen subgroup

Over the complex numbers, every Ising class generates the kernel of
superization. Indeed, pointedness rules out every even charge index.
Scalar transport preserves both the dimension and pointedness tests
defining the Ising subgroup, hence its order and its generators.
Over any small algebraically closed field of characteristic zero the
Ising subgroup is cyclic of order sixteen and lies in the kernel.

The statement follows quantum-topology 4934c65, R0765, copyright 2026 Anthropic PBC,
Apache-2.0.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory TensorCategory FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 180000

namespace Fermionic
open Witt

/-- Nonpointedness forces the positive central charge to have odd index. -/
theorem odd_multiple_of_ising {X : Model ℂ} (dim : fusionGlobalFPDim (C := X.C) ℂ = 4)
    (np : ¬ IsPointedTensorCategory (C := X.C)) :
    ∃ n : ℕ, Odd n ∧ classOf X = n • classOf Ising.model := by
  obtain ⟨i,p⟩ := X.ising_marking dim np
  let M : MinimalExtension (SVec ℂ) := ⟨X,i,p⟩
  have h : IsMinimalExtension i.F := M.isMinimalExtension
  obtain ⟨A,e⟩ := h.exists_modularExtension_sVec
  obtain ⟨r,hr,_⟩ := Mext.exists_positiveRibbon h
  let := SimpleClass.fintype ℂ X.C
  let n := Mext.index (Additive.ofMul A.cls)
  have charge : multiplicativeCentralCharge r =
      Complex.exp (2 * Real.pi * Complex.I * ((n.val : ℤ) / 2) / 8) := by
    rw [← Mext.chargePhase_of_over A e hr, HalfCharges.phase_int, zpow_natCast]
    exact HalfCharges.phase n
  have odd : Odd n.val := by
    apply Nat.not_even_iff_odd.mp
    exact fun a => np (h.pointed_of_even hr charge (by exact_mod_cast a)).1
  obtain ⟨E,_⟩ := e
  exact ⟨n.val, odd, (of_equivalence (X := A.toMinimal.X) (Y := X) E).symm.trans
    (Mext.witt_index A)⟩

/-- The choice of Ising model does not affect the generator statement. -/
theorem kernel_generated_by_ising {X : Model ℂ} (dim : fusionGlobalFPDim (C := X.C) ℂ = 4)
    (np : ¬ IsPointedTensorCategory (C := X.C)) :
    (SuperWitt.baseChange ℂ).ker = AddSubgroup.zmultiples (classOf X) := by
  obtain ⟨n,h,e⟩ := odd_multiple_of_ising dim np
  rw [SuperWitt.baseChange_ker,e]
  apply le_antisymm <;> apply AddSubgroup.zmultiples_le.mpr
  · have m := (AddSubgroup.zmultiples _).nsmul_mem
      (AddSubgroup.mem_zmultiples (n • classOf Ising.model)) (n ^ 3)
    rwa [odd_inverse h] at m
  · exact (AddSubgroup.zmultiples _).nsmul_mem (AddSubgroup.mem_zmultiples _) n

end Fermionic

namespace Witt.ChangeField

variable {L : Type} [Field L] [IsAlgClosed L] [CharZero L]

/-- Transport on Witt groups takes each Ising model to an Ising class. -/
theorem transport_ising (K M : Type) [Field K] [IsAlgClosed K] [CharZero K] [Algebra K L]
    [Field M] [IsAlgClosed M] [CharZero M] [Algebra K M]
    {X : Model L} (dim : fusionGlobalFPDim (C := X.C) L = 4)
    (np : ¬ IsPointedTensorCategory (C := X.C)) :
    ∃ Y : Model M, fusionGlobalFPDim (C := Y.C) M = 4 ∧
      ¬ IsPointedTensorCategory (C := Y.C) ∧ transport K L M (classOf X) = classOf Y := by
  obtain ⟨P,⟨e⟩⟩ := exists_form (K := K) L X
  obtain ⟨d,p⟩ := properties L M (Y := X) (X := P) e
  exact ⟨model M P, d.trans dim, mt p.mp np, transport_class L M (Y := X) (X := P) e⟩

/-- The whole Ising subgroup is transported onto the Ising subgroup. -/
theorem map_isingSubgroup (K L M : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field L] [IsAlgClosed L] [CharZero L] [Algebra K L]
    [Field M] [IsAlgClosed M] [CharZero M] [Algebra K M] :
    (isingSubgroup L).map (transport K L M).toAddMonoidHom = isingSubgroup M := by
  apply le_antisymm
  · rw [AddSubgroup.map_le_iff_le_comap, isingSubgroup, AddSubgroup.closure_le]
    rintro _ ⟨X,d,np,rfl⟩
    obtain ⟨Y,q,p,e⟩ := transport_ising K M d np
    exact AddSubgroup.subset_closure ⟨Y,q,p,e.symm⟩
  · rw [isingSubgroup, AddSubgroup.closure_le]
    rintro _ ⟨Y,d,np,rfl⟩
    obtain ⟨X,q,p,e⟩ := transport_ising K L d np
    refine ⟨classOf X,AddSubgroup.subset_closure ⟨X,q,p,rfl⟩,?_⟩
    rw [← e]
    exact (transport K L M).apply_symm_apply _

end Witt.ChangeField

namespace Witt

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]

/-- Every Ising class generates the Ising subgroup. -/
theorem Model.ising_generator {X : Model k} (d : fusionGlobalFPDim (C := X.C) k = 4)
    (np : ¬ IsPointedTensorCategory (C := X.C)) :
    isingSubgroup k = AddSubgroup.zmultiples (classOf X) := by
  let K := algebraicClosure ℚ ℂ
  let e : K →ₐ[ℚ] k := IsAlgClosed.lift
  let := e.toRingHom.toAlgebra
  let f := ChangeField.transport K k ℂ
  apply AddSubgroup.map_injective (f := f.toAddMonoidHom) f.injective
  obtain ⟨Y,q,p,eq⟩ := ChangeField.transport_ising K ℂ d np
  rw [ChangeField.map_isingSubgroup, AddMonoidHom.map_zmultiples,
    AddEquiv.coe_toAddMonoidHom,eq, ← Fermionic.kernel_eq_isingSubgroup,
    Fermionic.kernel_generated_by_ising q p]

/-- Cyclicity of the Ising subgroup, transported through the indicated field. -/
def isingEquivOfField (K : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Algebra K k] [Algebra K ℂ] : isingSubgroup k ≃+ ZMod 16 := by
  let f := ChangeField.transport K k ℂ
  let t := (isingSubgroup k).equivMapOfInjective f.toAddMonoidHom f.injective
  have e : (isingSubgroup k).map f.toAddMonoidHom = (SuperWitt.baseChange ℂ).ker :=
    (ChangeField.map_isingSubgroup K k ℂ).trans Fermionic.kernel_eq_isingSubgroup.symm
  refine t.trans ?_
  rw [e]
  exact SuperWitt.isingEquiv.symm

theorem ising_cyclic (k : Type) [Field k] [IsAlgClosed k] [CharZero k] :
    Nonempty (isingSubgroup k ≃+ ZMod 16) := by
  let K := algebraicClosure ℚ ℂ
  let e : K →ₐ[ℚ] k := IsAlgClosed.lift
  let := e.toRingHom.toAlgebra
  exact ⟨isingEquivOfField K⟩

/-- The order does not depend on the ground field or the choice of Ising model. -/
theorem card_isingSubgroup (k : Type) [Field k] [IsAlgClosed k] [CharZero k] :
    Nat.card (isingSubgroup k) = 16 := by
  obtain ⟨e⟩ := ising_cyclic k
  rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, ZMod.card]

theorem Model.order_of_ising {X : Model k} (d : fusionGlobalFPDim (C := X.C) k = 4)
    (np : ¬ IsPointedTensorCategory (C := X.C)) :
    addOrderOf (classOf X) = 16 := by
  rw [← Nat.card_zmultiples, ← X.ising_generator d np, card_isingSubgroup]

/-- For any object and morphism universes, a braided nonpointed category of
dimension four is nondegenerate and presents a generator of the Ising subgroup. -/
theorem exists_ising_generator {C : Type*} [Category* C] [BraidedFusionCategory k C]
    (dim : fusionGlobalFPDim (C := C) k = 4) (np : ¬ IsPointedTensorCategory (C := C)) :
    IsMugerNondegenerate C ∧ ∃ X : Model k, Nonempty (LinearBraidedEquivalence k C X.C) ∧
      isingSubgroup k = AddSubgroup.zmultiples (classOf X) := by
  obtain ⟨D,cat,fus,e,lin,⟨mon⟩⟩ := FusionCategory.exists_standard_model k C
  let := e.inverseMonoidal
  obtain ⟨b,⟨br⟩⟩ := exists_braidingChoice e.inverse
  let := BraidedFusionCategory.ofExisting k D
  let := Functor.additive_of_preserves_binary_products e.functor
  let := Functor.additive_of_preserves_binary_products e.inverse
  have d : fusionGlobalFPDim (C := D) k = 4 := (fusionGlobalFPDim_equivalence k e).symm.trans dim
  have n : ¬ IsPointedTensorCategory (C := D) := by
    intro p
    apply np
    intro Y sy
    exact (isTensorInvertible_map_iff e.functor Y).mp (p _ (simple_obj e.functor Y))
  have nd := FusionGrading.nondegenerate_of_four_nonpointed k d n
  let X := ofCategory k D nd
  let E : LinearBraidedEquivalence k D C :=
    { equiv := e.symm, braided := br, additive := inferInstanceAs e.inverse.Additive,
      linear := Equivalence.inverseLinear (R := k) e }
  exact ⟨IsMugerNondegenerate.of_equivalence e.inverse nd, X, ⟨E.symm⟩, X.ising_generator d n⟩

end Witt
end CatLib

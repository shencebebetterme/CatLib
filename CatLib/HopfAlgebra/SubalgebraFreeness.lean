/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 16:15:22 +08:00
-/
module

public import CatLib.HopfAlgebra.Transport
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Algebra.Algebra.Subalgebra.MulOpposite
public import Canon.RingTheory.HopfAlgebra.HopfSubalgebra
public import Canon.RingTheory.HopfAlgebra.RestrictedStructure
import Canon.RingTheory.HopfAlgebra.NicholsZoeller.Proofs
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.Finite

/-! # Nichols–Zoeller over the original field

The image of a bialgebra map between Hopf algebras is closed under the
antipode, even if the map is not injective. Apply the rank argument for
semilinear coactions (quantum-topology R592–594) to that image. For an
embedding, transport the two free structures back along its corestriction.
-/

@[expose] public section
noncomputable section
namespace CatLib
open HopfAlgebra
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] {B H : Type*} [Ring B] [Ring H]
  [HopfAlgebra k B] [HopfAlgebra k H]

theorem isHopfSubalgebra_range (f : B →ₐc[k] H) : IsHopfSubalgebra f.toAlgHom.range where
  comul_mem := by
    rintro _ ⟨x, rfl⟩
    let r := f.toAlgHom.rangeRestrict
    let v := f.toAlgHom.range.val
    refine ⟨Algebra.TensorProduct.map r r (Coalgebra.comul (R := k) x), ?_⟩
    change ((Algebra.TensorProduct.map v v).comp (Algebra.TensorProduct.map r r))
      (Coalgebra.comul x) = _
    rw [← Algebra.TensorProduct.map_comp]
    exact CoalgHomClass.map_comp_comul_apply f x
  antipode_mem := by
    rintro _ ⟨x, rfl⟩
    exact ⟨antipode k x, (antipode_bialgHom f x).symm⟩

variable [FiniteDimensional k H]

/-- A bialgebra image carries the restricted structure and has free left
and right regular extensions, including for maps with nonzero kernel. -/
theorem hopf_image_freeness (f : B →ₐc[k] H) :
    let K := f.toAlgHom.range
    (∃ i : HopfAlgebra k K, IsRestrictedStructure K i) ∧
      Module.Free K H ∧ Module.Free K.op H ∧ Module.finrank k K ∣ Module.finrank k H := by
  have h := isHopfSubalgebra_range k f
  exact ⟨h.free_left_proved.1, h.free_left_proved.2, h.free_right_proved, h.finrank_dvd_proved⟩

theorem hopf_embedding_free_left (f : B →ₐc[k] H) (hf : Function.Injective f) :
    letI := Module.compHom H f.toAlgHom.toRingHom
    Module.Free B H := by
  let := Module.compHom H f.toAlgHom.toRingHom
  let e := (AlgEquiv.ofInjective f.toAlgHom hf).toRingEquiv
  have := RingHomInvPair.of_ringEquiv e
  have := RingHomInvPair.of_ringEquiv_symm e
  let j : H ≃ₛₗ[(e : B →+* f.toAlgHom.range)] H :=
    { AddEquiv.refl H with map_smul' := by intros; rfl }
  have := (hopf_image_freeness k f).2.1
  exact Module.Free.of_equiv j.symm

theorem hopf_embedding_free_right (f : B →ₐc[k] H) (hf : Function.Injective f) :
    letI := Module.compHom H (RingHom.op f.toAlgHom.toRingHom)
    Module.Free Bᵐᵒᵖ H := by
  let := Module.compHom H (RingHom.op f.toAlgHom.toRingHom)
  let e := ((AlgEquiv.op (AlgEquiv.ofInjective f.toAlgHom hf)).trans
    f.toAlgHom.range.mopAlgEquivOp).toRingEquiv
  have := RingHomInvPair.of_ringEquiv e
  have := RingHomInvPair.of_ringEquiv_symm e
  let j : H ≃ₛₗ[(e : Bᵐᵒᵖ →+* f.toAlgHom.range.op)] H :=
    { AddEquiv.refl H with map_smul' := by intros; rfl }
  have := (hopf_image_freeness k f).2.2.1
  exact Module.Free.of_equiv j.symm

theorem hopf_embedding_finrank_dvd (f : B →ₐc[k] H) (hf : Function.Injective f) :
    Module.finrank k B ∣ Module.finrank k H := by
  rw [(AlgEquiv.ofInjective f.toAlgHom hf).toLinearEquiv.finrank_eq]
  exact (hopf_image_freeness k f).2.2.2

/-- A finite free module over a finite-dimensional algebra has a basis
of size the quotient of the two dimensions. -/
private theorem basisOfFree (k : Type*) [Field k] (R : Type*) [Ring R] [Algebra k R]
    [Nontrivial R] [FiniteDimensional k R] (M : Type*) [AddCommGroup M] [Module k M]
    [FiniteDimensional k M] [Nontrivial M] [Module R M] [IsScalarTower k R M] [Module.Free R M] :
    ∃ n : ℕ, 0 < n ∧ Module.finrank k M = Module.finrank k R * n ∧
      Nonempty (M ≃ₗ[R] (Fin n → R)) := by
  have : IsNoetherianRing R := IsNoetherianRing.of_finite k _
  have : Module.Finite R M := Module.Finite.of_restrictScalars_finite k R M
  have h := Module.finrank_mul_finrank k R M
  refine ⟨_, ?_, h.symm, ⟨(Module.finBasis R M).equivFun⟩⟩
  exact Nat.pos_of_ne_zero fun e => (Module.finrank_pos (R := k) (M := M)).ne'
    (h.symm.trans (by rw [e, mul_zero]))

/-- Left and right freeness have the same multiplicity for the given inclusion.
No compatibility of the two bases is required. -/
theorem hopf_embedding_bases (f : B →ₐc[k] H) (hf : Function.Injective f) :
    letI := Module.compHom H f.toAlgHom.toRingHom
    letI := Module.compHom H (RingHom.op f.toAlgHom.toRingHom)
    ∃ n : ℕ, 0 < n ∧ Module.finrank k H = Module.finrank k B * n ∧
      Nonempty (H ≃ₗ[B] (Fin n → B)) ∧ Nonempty (H ≃ₗ[Bᵐᵒᵖ] (Fin n → Bᵐᵒᵖ)) := by
  let := Module.compHom H f.toAlgHom.toRingHom
  let := Module.compHom H (RingHom.op f.toAlgHom.toRingHom)
  have : Nontrivial H := (Bialgebra.counitAlgHom k H).toRingHom.domain_nontrivial
  have : Nontrivial B := (Bialgebra.counitAlgHom k B).toRingHom.domain_nontrivial
  have : FiniteDimensional k B := FiniteDimensional.of_injective f.toLinearMap hf
  have : FiniteDimensional k Bᵐᵒᵖ := Module.Finite.equiv (MulOpposite.opLinearEquiv k)
  have : IsScalarTower k B H := ⟨fun c b x => by
    change f (c • b) * x = c • (f b * x)
    rw [map_smul, smul_mul_assoc]⟩
  have : IsScalarTower k Bᵐᵒᵖ H := ⟨fun c b x => by
    change x * f (c • b.unop) = c • (x * f b.unop)
    rw [map_smul, mul_smul_comm]⟩
  have := hopf_embedding_free_left k f hf
  have := hopf_embedding_free_right k f hf
  obtain ⟨n, hn, dn, L⟩ := basisOfFree k B H
  obtain ⟨m, _, dm, R⟩ := basisOfFree k Bᵐᵒᵖ H
  rw [← (MulOpposite.opLinearEquiv k (M := B)).finrank_eq] at dm
  have e := Nat.eq_of_mul_eq_mul_left (Module.finrank_pos (R := k) (M := B)) (dn.symm.trans dm)
  exact ⟨n, hn, dn, L, e.symm ▸ R⟩

end CatLib

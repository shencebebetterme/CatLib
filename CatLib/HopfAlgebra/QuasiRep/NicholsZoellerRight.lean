/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 10:16:51 +08:00
-/
module

public import CatLib.HopfAlgebra.QuasiRep.NicholsZoellerField
public import CatLib.HopfAlgebra.Opposite
public import CatLib.HopfAlgebra.FiniteAntipode

/-! # Right bases for Hopf algebra inclusions -/

@[expose] public section
namespace CatLib
open HopfAlgebra
set_option backward.isDefEq.respectTransparency false
variable (k : Type*) [Field k] {B H : Type*} [Ring B] [Ring H]
    [HopfAlgebra k B] [HopfAlgebra k H] [FiniteDimensional k H]
    (f : B →ₐc[k] H) (hf : Function.Injective f)

include hf

/-- The antipode carries a left basis to a right basis. -/
theorem exists_right_basis_of_injective_bialgHom :
    letI := Module.compHom H (RingHom.op f.toAlgHom.toRingHom)
    ∃ n : ℕ, 0 < n ∧ Module.finrank k H = Module.finrank k B * n ∧
      Nonempty (H ≃ₗ[Bᵐᵒᵖ] (Fin n → Bᵐᵒᵖ)) := by
  let := Module.compHom H (RingHom.op f.toAlgHom.toRingHom)
  let := Module.compHom H f.toAlgHom.toRingHom
  let : FiniteDimensional k B := FiniteDimensional.of_injective f.toLinearMap hf
  obtain ⟨n,pos,dim,⟨e⟩⟩ := exists_basis_of_injective_bialgHom k f hf
  let s := MulOpposite.antipodeAlgEquivOp (finite_antipode_bijective k B)
  let t := LinearEquiv.ofBijective _ (finite_antipode_bijective k H)
  let u := (t.symm.toAddEquiv.trans e.toAddEquiv).trans
    (AddEquiv.piCongrRight fun _ : Fin n => s.toAddEquiv)
  refine ⟨n,pos,dim,⟨{ u with map_smul' := ?_ }⟩⟩
  intro b x
  obtain ⟨a,rfl⟩ := s.surjective b
  obtain ⟨y,rfl⟩ := t.surjective x
  have h : (s a) • (t y) = t (a • y) := by
    change antipode k y * f (antipode k a) = antipode k (f a * y)
    rw [antipode_mul_antidistrib,antipode_bialgHom]
  ext i
  change s (e (t.symm ((s a) • t y)) i) = s a * s (e (t.symm (t y)) i)
  rw [h,t.symm_apply_apply,t.symm_apply_apply,map_smul,Pi.smul_apply,smul_eq_mul,map_mul]

theorem free_right_of_injective_bialgHom :
    letI := Module.compHom H (RingHom.op f.toAlgHom.toRingHom)
    Module.Free Bᵐᵒᵖ H := by
  let := Module.compHom H (RingHom.op f.toAlgHom.toRingHom)
  obtain ⟨_,_,_,⟨e⟩⟩ := exists_right_basis_of_injective_bialgHom k f hf
  exact Module.Free.of_equiv e.symm

end CatLib

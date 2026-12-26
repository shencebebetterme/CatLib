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

/-- The right basis has the same cardinality as the left basis. -/
theorem exists_right_basis_of_injective_bialgHom :
    letI := Module.compHom H (RingHom.op f.toAlgHom.toRingHom)
    ∃ n : ℕ, 0 < n ∧ Module.finrank k H = Module.finrank k B * n ∧
      Nonempty (H ≃ₗ[Bᵐᵒᵖ] (Fin n → Bᵐᵒᵖ)) := by
  obtain ⟨n, hn, h, _, R⟩ := hopf_embedding_bases k f hf
  exact ⟨n, hn, h, R⟩

theorem free_right_of_injective_bialgHom :
    letI := Module.compHom H (RingHom.op f.toAlgHom.toRingHom)
    Module.Free Bᵐᵒᵖ H :=
  hopf_embedding_free_right k f hf

end CatLib

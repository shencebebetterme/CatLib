/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:04:54 +08:00
-/
module

public import CatLib.HopfAlgebra.QuasiRep.NicholsZoeller
public import CatLib.HopfAlgebra.SubalgebraFreeness
public import CatLib.HopfAlgebra.FiniteModuleRep.DescendBasis
public import Mathlib.RingTheory.HopfAlgebra.TensorProduct
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # Nichols–Zoeller freeness over any field (EGNO 6.2.6)

The image of the bialgebra embedding acts by restriction on both sides.
The coaction rank argument computes both multiplicities over the original
field. The base-change lemmas remain available for descent arguments.
-/

@[expose] public section
noncomputable section
namespace CatLib
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] {B H : Type*} [Ring B] [Ring H]

/-- An injective bialgebra map remains injective after extending scalars. -/
theorem bialgHom_baseChange_injective (K : Type*) [Field K] [Algebra k K]
    [Bialgebra k B] [Bialgebra k H] (f : B →ₐc[k] H) (hf : Function.Injective f) :
    Function.Injective (Bialgebra.TensorProduct.map (BialgHom.id K K) f) :=
  Module.Flat.lTensor_preserves_injective_linearMap (M := K) f.toLinearMap hf

variable [HopfAlgebra k B] [HopfAlgebra k H]

/-- Dimension divisibility for a scalar extension implies divisibility over
the original field, even if the two algebras inhabit different universes. -/
theorem finrank_dvd_of_baseChange (K : Type*) [Field K] [Algebra k K]
    (f : B →ₐc[k] H) (hf : Function.Injective f)
    (hK : ∀ g : K ⊗[k] B →ₐc[K] K ⊗[k] H, Function.Injective g →
      Module.finrank K (K ⊗[k] B) ∣ Module.finrank K (K ⊗[k] H)) :
    Module.finrank k B ∣ Module.finrank k H := by
  have h := hK _ (bialgHom_baseChange_injective k K f hf)
  rwa [Module.finrank_baseChange, Module.finrank_baseChange] at h

/-- Nichols–Zoeller divisibility for a Hopf subalgebra over an arbitrary field.
Its finite dimension follows from injectivity into the ambient algebra. -/
theorem finrank_dvd_of_injective_bialgHom_of_field [FiniteDimensional k H]
    (f : B →ₐc[k] H) (hf : Function.Injective f) : Module.finrank k B ∣ Module.finrank k H :=
  hopf_embedding_finrank_dvd k f hf

/-- A finite-dimensional Hopf algebra over any field admits a left basis
over every Hopf subalgebra, of cardinality the ratio of the dimensions. -/
theorem exists_basis_of_injective_bialgHom [FiniteDimensional k H]
    (f : B →ₐc[k] H) (hf : Function.Injective f) :
    letI := Module.compHom H f.toAlgHom.toRingHom
    ∃ n : ℕ, 0 < n ∧ Module.finrank k H = Module.finrank k B * n ∧
      Nonempty (H ≃ₗ[B] (Fin n → B)) := by
  obtain ⟨n, hn, h, L, _⟩ := hopf_embedding_bases k f hf
  exact ⟨n, hn, h, L⟩

/-- Nichols–Zoeller freeness without a splitting-field assumption. -/
theorem free_of_injective_bialgHom_of_field [FiniteDimensional k H]
    (f : B →ₐc[k] H) (hf : Function.Injective f) :
    letI := Module.compHom H f.toAlgHom.toRingHom
    Module.Free B H :=
  hopf_embedding_free_left k f hf

end CatLib

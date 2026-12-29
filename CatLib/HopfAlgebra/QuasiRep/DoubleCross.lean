/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 21:20:24 +08:00
-/
module

public import CatLib.HopfAlgebra.QuasiRep.DualProduct
public import CatLib.HopfAlgebra.QuasiRep.Hopf
public import CatLib.HopfAlgebra.FiniteModuleRep.Restriction
public import CatLib.TensorCategory.Factorization.Classes

/-! # Exact factorization for the dual of a double cross product -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory FiniteModuleRep FiniteFactorization Coalgebra WithConv
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
universe u
variable {k A B C : Type u} [Field k] [Ring A] [Ring B] [Ring C]
    [HopfAlgebra k A] [HopfAlgebra k B] [HopfAlgebra k C]
    [FiniteDimensional k A] [FiniteDimensional k B] [FiniteDimensional k C]

namespace FiniteModuleRep
open QuasiBialgebra

def strictHom (f : B →ₐc[k] A) : (ofBialgebra k B).Hom (ofBialgebra k A) where
  toAlgHom := f.toAlgHom
  counit := CoalgHomClass.counit_comp_apply f
  delta := CoalgHomClass.map_comp_comul_apply f
  associator := map_one _

/-- The coproduct criterion with the usual tensor product of Hopf modules. -/
theorem exact_of_projection [IsAlgClosed k] (f : B →ₐc[k] A) (g : B →ₐc[k] C)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (bij : Function.Bijective ((Algebra.TensorProduct.map f.toAlgHom g.toAlgHom).comp
      (Bialgebra.comulAlgHom k B))) :
    letI := finiteTensorCategory (finite_antipode_bijective k B)
    Exact (k:=k) (restrict k f.toAlgHom) (restrict k g.toAlgHom) := by
  let := finiteTensorCategory (finite_antipode_bijective k B)
  let := finiteTensorCategory (finite_antipode_bijective k A)
  let := finiteTensorCategory (finite_antipode_bijective k C)
  let := restrictMonoidal k f
  let := restrictMonoidal k g
  let : IsTensorFunctor k (restrict k f.toAlgHom) := { exactSeq := fun _ h => h.map_of_exact _ }
  let : IsTensorFunctor k (restrict k g.toAlgHom) := { exactSeq := fun _ h => h.map_of_exact _ }
  let : (restrict k f.toAlgHom).Full := FiniteModuleRep.restrict_full k f.toAlgHom hf
  let : (restrict k g.toAlgHom).Full := FiniteModuleRep.restrict_full k g.toAlgHom hg
  obtain ⟨D,d⟩ := deligne_of_pair (strictHom f) (strictHom g)
    (QuasiAntipode.ofHopfAlgebra k B)
    (QuasiAntipode.ofHopfAlgebra_bijective k B (finite_antipode_bijective k B))
    (QuasiAntipode.ofHopfAlgebra k A)
    (QuasiAntipode.ofHopfAlgebra_bijective k A (finite_antipode_bijective k A))
    (QuasiAntipode.ofHopfAlgebra k C)
    (QuasiAntipode.ofHopfAlgebra_bijective k C (finite_antipode_bijective k C)) bij
  apply exact_of_product D
  intro X Y
  rw [d]
  exact ⟨Iso.refl _⟩

/-- Package the two full tensor embeddings, retaining the given middle category. -/
def projectionDiagram (f : B →ₐc[k] A) (g : B →ₐc[k] C)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (h : letI := finiteTensorCategory (finite_antipode_bijective k B)
         Exact (k:=k) (restrict k f.toAlgHom) (restrict k g.toAlgHom)) :
    letI := finiteTensorCategory (finite_antipode_bijective k A)
    letI := finiteTensorCategory (finite_antipode_bijective k C)
    Diagram k (FiniteModuleRep k C) (FiniteModuleRep k A) := by
  let := finiteTensorCategory (finite_antipode_bijective k A)
  let := finiteTensorCategory (finite_antipode_bijective k C)
  let := finiteTensorCategory (finite_antipode_bijective k B)
  let := restrictMonoidal k f
  let := restrictMonoidal k g
  let : IsTensorFunctor k (restrict k f.toAlgHom) := { exactSeq := fun _ h => h.map_of_exact _ }
  let : IsTensorFunctor k (restrict k g.toAlgHom) := { exactSeq := fun _ h => h.map_of_exact _ }
  let : (restrict k f.toAlgHom).Full := FiniteModuleRep.restrict_full k f.toAlgHom hf
  let : (restrict k g.toAlgHom).Full := FiniteModuleRep.restrict_full k g.toAlgHom hg
  exact { middle := FiniteModuleRep k B
          first := restrict k f.toAlgHom
          second := restrict k g.toAlgHom
          exact := h }

end FiniteModuleRep

namespace QuantumDouble
attribute [local instance] dualHopfAlgebra
variable (f : A →ₐc[k] B) (g : C →ₐc[k] B)
local notation "L" => OrderedPresentation.ordered f.toAlgHom g.toAlgHom

omit [FiniteDimensional k A] [FiniteDimensional k B] [FiniteDimensional k C] in
theorem ordered_injections (h : Function.Injective (L)) :
    Function.Injective f ∧ Function.Injective g := by
  constructor
  · intro a b w
    have e : a ⊗ₜ[k] (1:C) = b ⊗ₜ[k] (1:C) := h (congrArg (· * g 1) w)
    have u := congrArg (fun t => TensorProduct.rid k A
      ((counit (R:=k) (A:=C)).lTensor A t)) e
    simpa using u
  · intro a b w
    have e : (1:A) ⊗ₜ[k] a = (1:A) ⊗ₜ[k] b := h (congrArg (f 1 * ·) w)
    have u := congrArg (fun t => TensorProduct.lid k C
      ((counit (R:=k) (A:=A)).rTensor C t)) e
    simpa using u

local notation "V" => WithConv (Module.Dual k B)

local instance doubleCrossFiniteV : FiniteDimensional k (V) :=
  Module.Finite.equiv (WithConv.linearEquiv k (Module.Dual k B)).symm

/-- Basak–Gelaki, Example 4.5. Ordered multiplication alone suffices. -/
theorem double_cross [IsAlgClosed k] (h : Function.Bijective (L)) :
    letI := finiteTensorCategory (finite_antipode_bijective k (V))
    Exact (k:=k) (restrict k (transpose f).toAlgHom) (restrict k (transpose g).toAlgHom) := by
  obtain ⟨i,j⟩ := ordered_injections f g h.1
  exact exact_of_projection (transpose f) (transpose g) (transpose_onto f i) (transpose_onto g j)
    ((dualProjection_iff f g).mpr h)

/-- Keep the prescribed second factor when it is identified through
a Hopf algebra isomorphism, for example by evaluation into a bidual. -/
theorem double_cross_equiv [IsAlgClosed k] (h : Function.Bijective (L))
    {E : Type u} [Ring E] [HopfAlgebra k E] [FiniteDimensional k E]
    (e : WithConv (Module.Dual k C) ≃ₐc[k] E) :
    letI := finiteTensorCategory (finite_antipode_bijective k (V))
    Exact (k:=k) (restrict k (transpose f).toAlgHom)
      (restrict k (e.toBialgHom.comp (transpose g)).toAlgHom) := by
  obtain ⟨i,j⟩ := ordered_injections f g h.1
  apply exact_of_projection (transpose f) (e.toBialgHom.comp (transpose g))
    (transpose_onto f i) (e.surjective.comp (transpose_onto g j))
  have hid : Function.Bijective (LinearMap.id (R:=k) (M:=WithConv (Module.Dual k A))) :=
    Function.bijective_id
  have he : Function.Bijective e.toLinearEquiv.toLinearMap := e.bijective
  have w := (TensorProduct.map_bijective hid he).comp ((dualProjection_iff f g).mpr h)
  convert w using 1
  funext p
  change TensorProduct.map (pull f) (e.toLinearEquiv.toLinearMap.comp (pull g))
    (comul (R:=k) p) =
    TensorProduct.map LinearMap.id e.toLinearEquiv.toLinearMap
      (TensorProduct.map (pull f) (pull g) (comul (R:=k) p))
  rw [TensorProduct.map_map]
  rfl

theorem reverse_double_cross [IsAlgClosed k] (h : Function.Bijective (L))
    {E : Type u} [Ring E] [HopfAlgebra k E] [FiniteDimensional k E]
    (e : WithConv (Module.Dual k C) ≃ₐc[k] E) :
    letI := finiteTensorCategory (finite_antipode_bijective k (V))
    Exact (k:=k) (restrict k (e.toBialgHom.comp (transpose g)).toAlgHom)
      (restrict k (transpose f).toAlgHom) := by
  let i := transpose f
  let j := e.toBialgHom.comp (transpose g)
  let : FiniteDimensional k (WithConv (Module.Dual k A)) :=
    Module.Finite.equiv (WithConv.linearEquiv k (Module.Dual k A)).symm
  let := finiteTensorCategory (finite_antipode_bijective k (V))
  let := finiteTensorCategory (finite_antipode_bijective k E)
  let := finiteTensorCategory (finite_antipode_bijective k (WithConv (Module.Dual k A)))
  let := restrictMonoidal k i
  let := restrictMonoidal k j
  let : IsTensorFunctor k (restrict k i.toAlgHom) := { exactSeq := fun _ h => h.map_of_exact _ }
  let : IsTensorFunctor k (restrict k j.toAlgHom) := { exactSeq := fun _ h => h.map_of_exact _ }
  obtain ⟨x,y⟩ := ordered_injections f g h.1
  let : (restrict k i.toAlgHom).Full := FiniteModuleRep.restrict_full k i.toAlgHom (transpose_onto f x)
  let : (restrict k j.toAlgHom).Full := FiniteModuleRep.restrict_full k j.toAlgHom
    (e.surjective.comp (transpose_onto g y))
  exact Exact.reverse (i:=restrict k i.toAlgHom) (j:=restrict k j.toAlgHom)
    (double_cross_equiv f g h e)

end QuantumDouble
end CatLib

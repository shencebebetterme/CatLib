/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 20:36:07 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.Ordinary.QuasiHopf

/-! # Ordinary tensor sequences from maps of Hopf algebras -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteModuleRep.Standard
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical CatLib.FiniteVectorSpaces
open FiniteTensorCategory RelativeSequence
attribute [local instance] Abelian.hasFiniteBiproducts regularLinearModuleCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option quotPrecheck false
universe u

open QuasiBialgebra
attribute [local instance] tensor
variable {k A B C : Type u} [Field k] [Ring A] [Ring B] [Ring C]
    [HopfAlgebra k A] [HopfAlgebra k B] [HopfAlgebra k C]
    (f : A →ₐc[k] B) (g : C →ₐc[k] A)
local notation "I₀" => restrict k f.toAlgHom
local notation "F₀" => restrict k g.toAlgHom

def untwisted : (ofBialgebra k A).Hom (ofBialgebra k B) where
  toAlgHom := f.toAlgHom
  counit := CoalgHomClass.counit_comp_apply f
  delta := CoalgHomClass.map_comp_comul_apply f
  associator := map_one _

theorem tensor_restrict :
    letI := restrictMonoidal k f
    IsTensorFunctor k (I₀) := by
  let := restrictMonoidal k f
  exact { exactSeq := fun _ h => h.map_of_exact _ }

variable [FiniteDimensional k A] [FiniteDimensional k B] [FiniteDimensional k C] [IsAlgClosed k]
    (hf : Function.Surjective f) (hg : Function.Injective g)
    (h : ∀ z, f (g z) = algebraMap k B (Coalgebra.counit (R:=k) z))
    (d : Module.finrank k A ≤ Module.finrank k B * Module.finrank k C)

include hf hg h d in
theorem sequence : TensorExactSequence (I₀) (F₀) := by
  have s := exact_sequence (untwisted f) (untwisted g)
    (QuasiAntipode.ofHopfAlgebra k A)
    (QuasiAntipode.ofHopfAlgebra_bijective k A (finite_antipode_bijective k A))
    (QuasiAntipode.ofHopfAlgebra k B)
    (QuasiAntipode.ofHopfAlgebra_bijective k B (finite_antipode_bijective k B))
    (QuasiAntipode.ofHopfAlgebra k C)
    (QuasiAntipode.ofHopfAlgebra_bijective k C (finite_antipode_bijective k C))
    hf hg h d
  obtain ⟨n,m,p,t,u⟩ := s
  exact ⟨n,m,p,t,u⟩

omit [IsAlgClosed k] in
include h in
theorem standard_iso (s : TensorExactSequence (I₀) (F₀)) :
    letI := restrictMonoidal k f
    letI := restrictMonoidal k g
    letI := tensor_restrict f
    letI := tensor_restrict g
    letI := s.fiberMonoidal k
    MonoidallyIsomorphic (forget k B) (TensorExactSequence.fiber k (i := (I₀)) (F := (F₀))) := by
  let := restrictMonoidal k f
  let := restrictMonoidal k g
  let := tensor_restrict f
  let := tensor_restrict g
  let := s.fiberMonoidal k
  let a := QuasiAntipode.ofHopfAlgebra k C
  let ha := QuasiAntipode.ofHopfAlgebra_bijective k C (finite_antipode_bijective k C)
  have e := kernelMonoidal (untwisted f) (untwisted g) a ha h
  exact ⟨kernelIso (untwisted f) (untwisted g) a ha h,⟨e.unit,e.tensor⟩⟩

end CatLib.FiniteModuleRep.Standard

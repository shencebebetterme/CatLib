/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 06:58:30 +08:00
-/
module

public import CatLib.GroupTheory.LagrangianExtension.KernelSign
public import CatLib.GroupTheory.LagrangianExtension.CharacterGenerator

/-! # The natural Tate description of the kernel of forgetting the form -/
@[expose] public section
noncomputable section
namespace CatLib.LagrangianExtension
open SelfDualExt AbelianThreeCocycle Multiplicative
universe u
variable {A B k : Type u} [CommGroup A] [CommGroup B] [Field k] [IsAlgClosed k]
  [CharZero k] [Finite B] [Finite A]
attribute [local instance] rootableByUnitsOfIsAlgClosed
set_option backward.isDefEq.respectTransparency false
open QuadraticSign SwapCohomology

def cyclicKernel (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (B : Type u) [CommGroup B] [Finite B] [IsCyclic B] :
    (kernelSystem k).obj B ≃* (swapSystem k).obj B :=
  (signCoordinates k B).trans (cyclicSwap k B)

theorem cyclicKernel_natural [IsCyclic A] [IsCyclic B] (f : A →* B) (x : K k B) :
    cyclicKernel k A (onKernel f x) = (swapSystem k).map f (cyclicKernel k B x) := by
  obtain ⟨q,rfl⟩ := represent_surj x
  have : Finite (A →* kˣ) := Finite.of_equiv A
    (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity A k).some.symm.toEquiv
  obtain ⟨s,hs⟩ := powers (has_generator k A).choose_spec ((gen k B).comp f)
  rw [onKernel_rep]
  refine (congrArg (cyclicSwap k A) (signCoordinates_rep (pullForm f q))).trans ?_
  refine Eq.trans ?_ (congrArg ((swapSystem k).map f)
    (congrArg (cyclicSwap k B) (signCoordinates_rep q).symm))
  exact (cyclicSwap_map f s hs.symm (signHom k B q) (signHom k A (pullForm f q))
    (sign_map f (has_generator k B).choose_spec (has_generator k A).choose_spec
      s hs.symm q)).symm

abbrev Swap (k B : Type u) [Field k] [CommGroup B] :=
  Multiplicative (H (Characters k B))

def kernelSwap (k B : Type u) [Field k] [CommGroup B] [Finite B] [IsAlgClosed k] [CharZero k] :
    K k B ≃* Swap k B :=
  AdditiveInvariant.compare (kernelSystem k) (swapSystem k) (cyclicKernel k) B

theorem kernelSwap_natural (f : A →* B) (x : K k B) :
    kernelSwap k A (onKernel f x) = (swapSystem k).map f (kernelSwap k B x) :=
  AdditiveInvariant.compare_natural (kernelSystem k) (swapSystem k) (cyclicKernel k)
    (fun f x => cyclicKernel_natural f x) f x

def includeSwap (k B : Type u) [Field k] [CommGroup B] [Finite B] [IsAlgClosed k] [CharZero k] :
    Swap k B →* Classes k B :=
  (K k B).subtype.comp (kernelSwap k B).symm.toMonoidHom

theorem includeSwap_natural (f : A →* B) (x : Swap k B) :
    baseChange f (includeSwap k B x) = includeSwap k A ((swapSystem k).map f x) := by
  obtain ⟨y,rfl⟩ := (kernelSwap k B).surjective x
  rw [← kernelSwap_natural]
  simp only [includeSwap,MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,
    MulEquiv.symm_apply_apply]
  rfl

end CatLib.LagrangianExtension

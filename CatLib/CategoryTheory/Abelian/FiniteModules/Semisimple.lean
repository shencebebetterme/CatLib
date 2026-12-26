/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.CategoryTheory.Abelian.FiniteModules.Basic
public import Mathlib.RingTheory.SimpleModule.Basic
public import Mathlib.CategoryTheory.Preadditive.Biproducts

/-! # Semisimple rings and finite direct sums of simple modules -/

@[expose] public section
namespace CatLib.FiniteModules
open CategoryTheory CategoryTheory.Limits
universe v u

variable {R : Type u} [Ring R] [IsNoetherianRing R]

/-- A finite biproduct decomposition supplies a spanning family of simple submodules. -/
theorem isSemisimpleModule_of_hasSimpleBiproduct (X : FGModuleCat.{v} R)
    (h : HasSimpleBiproduct X) : IsSemisimpleModule R X := by
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := h
  refine (FGModuleCat.isoToLinearEquiv e).isSemisimpleModule_iff.2 ?_
  refine isSemisimpleModule_of_isSemisimpleModule_submodule'
    (p := fun j => LinearMap.range (b.ι j).hom.hom) (fun j => ?_) ?_
  · have : Mono (b.ι j) := by
      have : IsSplitMono (b.ι j) := IsSplitMono.mk' ⟨b.π j, by simp⟩
      infer_instance
    have : IsSimpleModule R (S j) := (simple_iff_isSimpleModule _).mp (hS j)
    have := IsSimpleModule.congr
      (LinearEquiv.ofInjective (b.ι j).hom.hom (injective_of_mono (b.ι j))).symm
    infer_instance
  · rw [eq_top_iff]
    intro y _
    have hy := congrArg (fun f : b.pt ⟶ b.pt => f.hom.hom y) (IsBilimit.total hb)
    change (∑ j, b.π j ≫ b.ι j).hom.hom y = y at hy
    rw [sum_hom_apply] at hy
    rw [← hy]
    exact Submodule.sum_mem _ fun j _ => Submodule.mem_iSup_of_mem j
      (LinearMap.mem_range_self (b.ι j).hom.hom ((b.π j).hom.hom y))

/-- Over a Noetherian ring, a finitely generated module that is a semisimple module is a
semisimple object of the category of finitely generated modules. -/
theorem hasSimpleBiproduct_of_isSemisimpleModule (X : FGModuleCat.{v} R)
    [IsSemisimpleModule R X] : HasSimpleBiproduct X := by
  classical
  obtain ⟨n, S, e, hS⟩ := IsSemisimpleModule.exists_linearEquiv_fin_dfinsupp R X
  have hfin : ∀ i, Module.Finite R (S i) := fun i =>
    Module.Finite.iff_fg.2 (IsNoetherian.noetherian (S i))
  let T : Fin n → FGModuleCat.{v} R := fun i => FGModuleCat.of R (S i)
  let b : Bicone T :=
    { pt := X
      π := fun i => FGModuleCat.ofHom
        ((DFinsupp.lapply (R := R) (M := fun i => S i) i) ∘ₗ e.toLinearMap)
      ι := fun i => FGModuleCat.ofHom
        (e.symm.toLinearMap ∘ₗ (DFinsupp.lsingle (R := R) (M := fun i => S i) i))
      ι_π := fun i j => by
        by_cases hij : i = j
        · subst hij
          rw [dite_eq_left rfl]
          ext x
          change (e (e.symm (DFinsupp.single i x)) i : X) = x
          rw [LinearEquiv.apply_symm_apply, DFinsupp.single_eq_same]
        · rw [dite_eq_right hij]
          ext x
          change (e (e.symm (DFinsupp.single i x)) j : X) = (0 : S j)
          rw [LinearEquiv.apply_symm_apply, DFinsupp.single_eq_of_ne (Ne.symm hij)] }
  refine ⟨n, T, b, fun i => (simple_iff_isSimpleModule _).2 (hS i), ⟨?_⟩, ⟨Iso.refl _⟩⟩
  refine isBilimitOfTotal b ?_
  ext y
  rw [sum_hom_apply]
  change ∑ j, e.symm (DFinsupp.single j (e y j)) = y
  have hsum : ∑ j, DFinsupp.single j (e y j) = e y := by
    refine DFinsupp.ext fun i => ?_
    rw [DFinsupp.finsetSum_apply, Finset.sum_eq_single i]
    · rw [DFinsupp.single_eq_same]
    · intro j _ hji
      rw [DFinsupp.single_eq_of_ne hji.symm]
    · intro h
      exact absurd (Finset.mem_univ i) h
  rw [← map_sum, hsum, LinearEquiv.symm_apply_apply]

/-- Over a Noetherian ring, the category of finitely generated modules is semisimple
exactly when the ring is semisimple. -/
theorem hasSimpleBiproducts_iff_isSemisimpleRing [Small.{v} R] :
    HasSimpleBiproducts (FGModuleCat.{v} R) ↔ IsSemisimpleRing R := by
  constructor
  · intro h
    have hfin : Module.Finite R (Shrink.{v} R) := Module.Finite.equiv (Shrink.linearEquiv R R).symm
    have := isSemisimpleModule_of_hasSimpleBiproduct (FGModuleCat.of R (Shrink.{v} R))
      (h.decompose _)
    exact (Shrink.linearEquiv R R).isSemisimpleModule_iff.1 this
  · intro h
    exact ⟨fun X => hasSimpleBiproduct_of_isSemisimpleModule X⟩

end CatLib.FiniteModules

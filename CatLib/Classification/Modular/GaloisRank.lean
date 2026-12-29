/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:54:53 +08:00
-/
module

public import CatLib.Classification.Modular.GaloisRows
public import CatLib.Classification.Modular.LowRankClasses

/-! # Combining orbit classifications at a fixed rank

The fusion table is unchanged under conjugation. The disjoint union of
the row classifications therefore also decomposes Galois orbits.
-/

@[expose] public section
noncomputable section
namespace CatLib
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

theorem OrbitSizes.of_equivariant_sigma
    {X : Type*} {I : Type} [Fintype I] {Y : I → Type*}
    (a : (ℂ ≃+* ℂ) → X → X) (b : ∀ i, (ℂ ≃+* ℂ) → Y i → Y i)
    (e : X ≃ Sigma Y) (eq : ∀ σ i y, e.symm ⟨i,b i σ y⟩ = a σ (e.symm ⟨i,y⟩))
    (w : I → Multiset ℕ) (h : ∀ i, OrbitSizes (GaloisRelated (b i)) (w i)) :
    OrbitSizes (GaloisRelated a) (∑ i, w i) := by
  let r (x y : Sigma Y) := GaloisRelated a (e.symm x) (e.symm y)
  apply OrbitSizes.congr (t := r) e (fun x y => by simp [r])
  apply OrbitSizes.sigma (w := w)
  · rintro x ⟨i,y⟩ ⟨σ,z⟩
    rw [← eq] at z
    have hxy := e.symm.injective z
    have hst := congrArg Sigma.fst hxy
    exact hst
  · intro i
    apply OrbitSizes.congr (Equiv.refl _) _ (h i)
    intro x y
    apply exists_congr
    intro σ
    rw [← eq,e.symm.injective.eq_iff]
    exact ⟨fun a => eq_of_heq (Sigma.mk.inj a).2,congrArg (Sigma.mk i)⟩

namespace LowRankModular
open FusionTable RibbonRealization
universe u
variable {n : ℕ} (lo : 2 ≤ n) (hi : n ≤ 5)
include lo hi

theorem ribbon_orbit_sizes (s : Fin (size n) → Multiset ℕ)
    (h : ∀ i, OrbitSizes (RibbonOrbit.{u,0} (rows n i).laws) (s i)) :
    OrbitSizes (ModularRankModel.RibbonOrbit.{u} n) (∑ i,s i) := by
  refine OrbitSizes.of_equivariant_sigma _ _ (ribbonClasses lo hi) ?_ s h
  intro σ i x
  obtain ⟨P,rfl⟩ := Quotient.exists_rep x
  rfl

theorem braided_orbit_sizes (s : Fin (size n) → Multiset ℕ)
    (h : ∀ i, OrbitSizes (BraidedOrbit.{u,0} (rows n i).laws) (s i)) :
    OrbitSizes (ModularRankModel.BraidedOrbit.{u} n) (∑ i,s i) := by
  refine OrbitSizes.of_equivariant_sigma _ _ (braidedClasses lo hi) ?_ s h
  intro σ i x
  obtain ⟨P,rfl⟩ := Quotient.exists_rep x
  rfl

end LowRankModular
end CatLib

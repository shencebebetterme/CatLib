/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 03:54:37 +08:00
-/
module
public import CatLib.FusionCategory.Frobenius.GenericWeightEquations

/-! # A common weight for different ranks and different systems of equations
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth.Torus
open Module Filter Topology Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 670000


open Hodge.Weighted
variable {ℓ : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
    {ι G : Type} [Fintype ι] {I Y : ι → Type}
    [∀ i, AddCommGroup (Y i)] [∀ i, Module ℂ (Y i)]

theorem Varies.sections {u : Point κ → ∀ i, Y i}
    (h : ∀ i, Varies (fun φ => u φ i)) : Varies u := by
  let f (i : ι) : Y i →ₗ[ℂ] (∀ i, Y i) := LinearMap.single (R := ℂ) (φ := Y) i
  have e : u = fun φ => ∑ i, f i (u φ i) :=
    funext fun φ => (LinearMap.sum_single_apply Y (u φ)).symm
  rw [e]
  exact Varies.sum _ fun i _ => (h i).map (f i)

def blocks (H : ∀ i, I i → Y i) (p : Σ i, I i) : ∀ i, Y i :=
  Pi.single p.1 (H p.1 p.2)

theorem blocks_iff {H : ∀ i, I i → Y i} {x : ∀ i, Y i} :
    x ∈ Submodule.span ℂ (range (blocks H)) ↔
      ∀ i, x i ∈ Submodule.span ℂ (range (H i)) := by
  constructor
  · intro m i
    let P : (∀ i, Y i) →ₗ[ℂ] Y i := LinearMap.proj i
    have le : Submodule.span ℂ (range (blocks H)) ≤
        (Submodule.span ℂ (range (H i))).comap P := by
      apply Submodule.span_le.mpr
      rintro _ ⟨⟨j,l⟩,rfl⟩
      change Pi.single j (H j l) i ∈ Submodule.span ℂ (range (H i))
      by_cases e : i = j
      · subst j; rw [Pi.single_eq_same]; exact Submodule.subset_span (mem_range_self l)
      rw [Pi.single_eq_of_ne e]; exact Submodule.zero_mem _
    exact le m
  intro h
  have t (i : ι) : Pi.single i (x i) ∈ Submodule.span ℂ (range (blocks H)) := by
    let E : Y i →ₗ[ℂ] (∀ i, Y i) := LinearMap.single (R := ℂ) (φ := Y) i
    have le : Submodule.span ℂ (range (H i)) ≤
        (Submodule.span ℂ (range (blocks H))).comap E := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact Submodule.subset_span (mem_range_self (f := blocks H) ⟨i,j⟩)
    exact le (h i)
  exact LinearMap.sum_single_apply Y x ▸
    (show ∑ i, Pi.single i (x i) ∈ Submodule.span ℂ (range (blocks H))
      from Submodule.sum_mem _ (fun i _ => t i))

variable [∀ i, FiniteDimensional ℂ (Y i)]

theorem solves_blocks (μ : Hodge.Weighted.Weights G) (H : ∀ i, I i → Y i)
    (C : ∀ i, G → Y i) (D : ∀ i, Y i) :
    Solves μ (blocks H) (fun g i => C i g) D ↔ ∀ i, Solves μ (H i) (C i) (D i) := by
  rw [Solves,blocks_iff]
  apply forall_congr'
  intro i
  have e : lift μ (fun g i => C i g) i = lift μ (C i) :=
    lift_map μ (fun g i => C i g) (LinearMap.proj i)
  rw [Pi.sub_apply,e]
  rfl

theorem generic_shared (H : ∀ i, Point κ → I i → Y i) (C : ∀ i, Point κ → G → Y i)
    (D : ∀ i, Point κ → Y i) (h : ∀ i j, Varies (fun φ => H i φ j))
    (c : ∀ i g, Varies (fun φ => C i φ g)) (d : ∀ i, Varies (D i))
    (roots : ∀ χ, ∃ μ, ∀ i, Solves μ (H i (atRoots κ χ)) (C i (atRoots κ χ)) (D i (atRoots κ χ))) :
    Generic fun φ => ∃ μ, ∀ i, Solves μ (H i φ) (C i φ) (D i φ) := by
  have l (p : Σ i, I i) :
      Varies (fun φ => blocks (fun i => H i φ) p) :=
    (h p.1 p.2).map (LinearMap.single (R := ℂ) (φ := Y) p.1)
  have a := generic_solves (fun φ => blocks (fun i => H i φ)) (fun φ g i => C i φ g)
    (fun φ i => D i φ) l (fun g => Varies.sections fun i => c i g)
    (Varies.sections d) (fun χ => (exists_congr fun μ => solves_blocks μ _ _ _).mpr (roots χ))
  exact a.mono fun φ t => (exists_congr fun μ => solves_blocks μ _ _ _).mp t

end CatLib.Frobenius.Growth.Torus

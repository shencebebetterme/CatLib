/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 03:53:21 +08:00
-/
module
public import CatLib.FusionCategory.Frobenius.OrbitDefects
public import CatLib.FusionCategory.Frobenius.WeightedLifts

/-! # Shared weights on an open set of parameters
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth.Torus
open Module Filter Topology Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 670000

variable {ℓ : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
variable {X Y Z I : Type} [AddCommGroup X] [Module ℂ X]
  [AddCommGroup Y] [Module ℂ Y] [AddCommGroup Z] [Module ℂ Z]

variable {U G : Type} [AddCommGroup U] [Module ℂ U]


open Hodge.Weighted
variable [FiniteDimensional ℂ Y]

def Solves (μ : Hodge.Weighted.Weights G) (H : I → Y) (C : G → Y) (D : Y) : Prop :=
  D - lift μ C ∈ Submodule.span ℂ (range H)

theorem solves_iff {H : I → Y} {C : G → Y} {D : Y} :
    (∃ μ, Solves μ H C D) ↔ D ∈ Submodule.span ℂ (range (Sum.elim C H)) := by
  have e : range (Sum.elim C H) = range C ∪ range H := by
    ext x
    constructor
    · rintro ⟨g|i,rfl⟩
      · exact Or.inl (mem_range_self g)
      exact Or.inr (mem_range_self i)
    rintro (⟨g,rfl⟩|⟨i,rfl⟩)
    · exact ⟨.inl g,rfl⟩
    exact ⟨.inr i,rfl⟩
  rw [e,Submodule.span_union,Submodule.mem_sup]
  constructor
  · rintro ⟨μ,h⟩
    exact ⟨_,lift_mem_span μ C,_,h,by abel⟩
  rintro ⟨M,m,N,n,rfl⟩
  obtain ⟨a,h⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp m
  refine ⟨weight a,?_⟩
  rwa [Solves,(weighted_sum a C).trans h,add_sub_cancel_left]

theorem solves_defects [FiniteDimensional ℂ X] (μ : Hodge.Weighted.Weights G)
    (L : I → X →ₗ[ℂ] Z) (B : U →ₗ[ℂ] Y) (C : G → X →ₗ[ℂ] Y) (D : X →ₗ[ℂ] Y) :
    Solves μ (defects L B) C D ↔
      ∀ x, (∀ i, L i x = 0) → ∃ u, D x = lift μ (fun g => C g x) + B u := by
  rw [Solves,defects_iff]
  have ap (x : X) : lift μ C x = lift μ (fun g => C g x) := lift_map μ C (LinearMap.applyₗ x)
  simp only [LinearMap.sub_apply,ap,sub_eq_iff_eq_add']

theorem generic_solves (H : Point κ → I → Y) (C : Point κ → G → Y) (D : Point κ → Y)
    (h : ∀ i, Varies (fun φ => H φ i)) (c : ∀ g, Varies (fun φ => C φ g)) (d : Varies D)
    (roots : ∀ χ, ∃ μ, Solves μ (H (atRoots κ χ)) (C (atRoots κ χ)) (D (atRoots κ χ))) :
    Generic fun φ => ∃ μ, Solves μ (H φ) (C φ) (D φ) := by
  simp only [solves_iff] at roots ⊢
  refine generic_membership (u := fun φ => Sum.elim (C φ) (H φ)) ?_ d roots
  rintro (g|i)
  · exact c g
  exact h i

end CatLib.Frobenius.Growth.Torus

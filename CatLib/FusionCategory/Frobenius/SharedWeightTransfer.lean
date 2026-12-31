/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 03:38:13 +08:00
-/
module
public import CatLib.FusionCategory.Frobenius.OrbitDefects
public import CatLib.FusionCategory.Frobenius.WeightedLifts

/-! # Specialization of one weight shared by every solution

The weight is chosen before the cocycle. Each cocycle may then use its
own auxiliary variables. Linear combinations of the input equations
and of all word operators are allowed in the same finite-dimensional span.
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

variable [FiniteDimensional ℂ X] [FiniteDimensional ℂ Y]

def Feasible (L : I → X →ₗ[ℂ] Z) (B : U →ₗ[ℂ] Y)
    (C : G → X →ₗ[ℂ] Y) (D : X →ₗ[ℂ] Y) : Prop :=
  ∃ μ : Hodge.Weighted.Weights G, ∀ x, (∀ i, L i x = 0) →
    ∃ u, D x = lift μ (fun g => C g x) + B u

def columns (L : I → X →ₗ[ℂ] Z) (B : U →ₗ[ℂ] Y)
    (C : G → X →ₗ[ℂ] Y) :=
  Sum.elim C (defects L B)

theorem feasible_iff (L : I → X →ₗ[ℂ] Z) (B : U →ₗ[ℂ] Y)
    (C : G → X →ₗ[ℂ] Y) (D : X →ₗ[ℂ] Y) :
    Feasible L B C D ↔ D ∈ Submodule.span ℂ (range (columns L B C)) := by
  have e : range (columns L B C) = range C ∪ range (defects L B) := by
    ext x
    constructor
    · rintro ⟨g|i,rfl⟩
      · exact Or.inl (mem_range_self g)
      exact Or.inr (mem_range_self i)
    rintro (⟨g,rfl⟩|⟨i,rfl⟩)
    · exact ⟨.inl g,rfl⟩
    exact ⟨.inr i,rfl⟩
  have ap (μ : Hodge.Weighted.Weights G) (x : X) :
      lift μ C x = lift μ (fun g => C g x) := lift_map μ C (LinearMap.applyₗ x)
  rw [e,Submodule.span_union,Submodule.mem_sup]
  constructor
  · rintro ⟨μ,h⟩
    refine ⟨_,lift_mem_span μ C,D - lift μ C,(defects_iff ..).mpr ?_,by abel⟩
    intro x hx
    obtain ⟨u,w⟩ := h x hx
    exact ⟨u,by rw [LinearMap.sub_apply,ap,w,add_sub_cancel_left]⟩
  rintro ⟨M,m,N,n,rfl⟩
  obtain ⟨a,h⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp m
  refine ⟨weight a,fun x hx => ?_⟩
  obtain ⟨u,k⟩ := (defects_iff ..).mp n x hx
  exact ⟨u,by rw [LinearMap.add_apply,k,← ap,(weighted_sum a C).trans h]⟩

theorem feasible_transfer (L : Point κ → I → X →ₗ[ℂ] Z)
    (B : Point κ → U →ₗ[ℂ] Y) (C : Point κ → G → X →ₗ[ℂ] Y) (D : Point κ → X →ₗ[ℂ] Y)
    (l : ∀ i x, Varies (fun φ => L φ i x)) (b : ∀ u, Varies (fun φ => B φ u))
    (c : ∀ g x, Varies (fun φ => C φ g x)) (d : ∀ x, Varies (fun φ => D φ x)) :
    ∃ m χ, Feasible (L (atTime κ m)) (B (atTime κ m)) (C (atTime κ m)) (D (atTime κ m)) ↔
      Feasible (L (atRoots κ χ)) (B (atRoots κ χ)) (C (atRoots κ χ)) (D (atRoots κ χ)) := by
  have t (i) : Varies (fun φ => columns (L φ) (B φ) (C φ) i) := by
    refine Varies.hom fun x => ?_
    rcases i with g | (f | ⟨j,a,y⟩)
    · exact c g x
    · exact b (f x)
    exact ((l j x).map a).smul (Varies.const y)
  obtain ⟨m,χ,w⟩ := membership (u := fun φ => columns (L φ) (B φ) (C φ)) t (Varies.hom d)
  exact ⟨m,χ,by rw [feasible_iff,feasible_iff]; exact w⟩

end CatLib.Frobenius.Growth.Torus

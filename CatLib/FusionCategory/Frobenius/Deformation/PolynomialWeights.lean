/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 04:44:59 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Deformation.PolynomialSystems
public import CatLib.FusionCategory.Frobenius.SharedWeightTransfer

/-! # Stability of a shared choice of weights

We keep all word columns. For the corrections, it suffices to
postcompose each equation and precompose the boundary operator with
matrix units. This keeps every varying column polynomial over ℤ.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Deformation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 730000

open Module Filter
variable {Ω I J L : Type} {x : Ω → I → ℂ}
variable {X Y Z : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup Z] [Module ℂ Z]
variable [Axes X] [Axes Y] [Axes Z]
open Axes
open Growth.Torus

variable {U G : Type} [AddCommGroup U] [Module ℂ U] [Axes U]

theorem in_span {W : Type} [AddCommGroup W] [Module ℂ W]
    {S : Submodule ℂ W} (f : X →ₗ[ℂ] W) (h : ∀ i, f (vec i) ∈ S) (v : X) :
    f v ∈ S := by
  have t : Submodule.span ℂ (range vec) ≤ S.comap f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact h i
  rw [Axes.span] at t
  exact t (Submodule.mem_top (x := v))

def auxiliary (A : J → X →ₗ[ℂ] Z) (B : U →ₗ[ℂ] Y) :
    idx (X →ₗ[ℂ] U) ⊕ (J × idx (Z →ₗ[ℂ] Y)) → X →ₗ[ℂ] Y :=
  Sum.elim (fun i => B.comp (vec i)) (fun j => (vec j.2).comp (A j.1))

variable [FiniteDimensional ℂ X] [FiniteDimensional ℂ Y]

theorem auxiliary_span (A : J → X →ₗ[ℂ] Z) (B : U →ₗ[ℂ] Y) :
    Submodule.span ℂ (range (auxiliary A B)) =
      Submodule.span ℂ (range (defects A B)) := by
  apply le_antisymm <;> apply Submodule.span_le.mpr
  · rintro _ ⟨i|⟨j,k⟩,rfl⟩
    · exact Submodule.subset_span (mem_range_self (f := defects A B) (.inl (vec i)))
    apply (defects_iff A B _).mpr
    intro x h
    exact ⟨0,by change vec k (A j x) = B 0; rw [h,map_zero,map_zero]⟩
  rintro _ ⟨f|⟨i,l,y⟩,rfl⟩
  · exact in_span (LinearMap.compRight ℂ B (M := X))
      (fun i => Submodule.subset_span (mem_range_self (f := auxiliary A B) (.inl i))) f
  exact in_span ((LinearMap.llcomp ℂ X Z Y).flip (A i))
      (fun j => Submodule.subset_span (mem_range_self (f := auxiliary A B) (.inr (i,j))))
      (l.smulRight y)

theorem range_sumElim {D E F : Type} (a : D → F) (b : E → F) :
    range (Sum.elim a b) = range a ∪ range b := by
  ext y
  simp [mem_range]

theorem criterion (A : J → X →ₗ[ℂ] Z) (B : U →ₗ[ℂ] Y)
    (C : G → X →ₗ[ℂ] Y) (D : X →ₗ[ℂ] Y) :
    Feasible A B C D ↔ D ∈ Submodule.span ℂ (range (Sum.elim C (auxiliary A B))) := by
  rw [feasible_iff,columns,range_sumElim,range_sumElim,Submodule.span_union,
    Submodule.span_union,auxiliary_span]


theorem feasible_stable {A : Ω → J → X →ₗ[ℂ] Z} {B : Ω → U →ₗ[ℂ] Y}
    {C : Ω → G → X →ₗ[ℂ] Y} {D : Ω → X →ₗ[ℂ] Y}
    (a : ∀ j, Family x (fun w => A w j)) (b : Family x B)
    (c : ∀ g, Family x (fun w => C w g)) (d : Family x D) (z : Ω) :
    ∀ᶠ w in around x z, Feasible (A w) (B w) (C w) (D w) ↔ Feasible (A z) (B z) (C z) (D z) := by
  let f w := Sum.elim (C w) (auxiliary (A w) (B w))
  have p (i) : Family x (fun w => f w i) := by
    rcases i with g|(i|⟨j,k⟩)
    · exact c g
    · exact Family.hom fun v hv => b.app ((Family.basis i).app hv)
    exact Family.hom fun v hv => (Family.basis k).app ((a j).app hv)
  simp only [criterion]
  exact Family.member (a := f) p d z
end CatLib.Frobenius.Deformation

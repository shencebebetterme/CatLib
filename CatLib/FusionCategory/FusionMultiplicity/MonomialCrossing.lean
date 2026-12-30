/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 19:11:16 +08:00
-/
module

public import CatLib.FusionCategory.FusionMultiplicity.Category
public import CatLib.Models.GradedVec.SupportedLines

/-! # Crossings permuting the summands of a multiplicity-free object -/

@[expose] public section
noncomputable section
namespace CatLib.FusionMultiplicity.Rules
open CategoryTheory FusionChannels
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {I k : Type} [Fintype I] [DecidableEq I] [Field k] {M : Type} [DecidableEq M] {N : Rules I M}

/-- Crossing a degree b moves the summand a to σ b a. The permutations
here are involutions, and composition respects the allowed fusion channels.
Each crossing preserves the multiplicity index of the trivalent vertex. -/
structure MonomialCrossing (N : Rules I M) (k : Type) [Field k] where
  support : Set I
  σ : I → I → I
  mem : ∀ b a, a ∈ support → σ b a ∈ support
  invol : ∀ b a, σ b (σ b a) = a
  mul : ∀ b c t, ∀ {u : M}, N.allows b c t u → ∀ a, σ t a = σ c (σ b a)
  channel : ∀ a, a ∈ support → ∀ b c u, N.allows a b c u = N.allows b (σ b a) c u
  R : I → I → I → k
  nz : ∀ a, a ∈ support → ∀ b c, ∀ {u : M}, N.allows a b c u → R a b c ≠ 0

namespace MonomialCrossing
variable (P : MonomialCrossing N k)
abbrev carrier := GradedVec.supportedLines k P.support (Set.toFinite _)
local notation "X" => P.carrier

def v (a : I) : Fiber X a := fun _ => 1

theorem off {a : I} (h : a ∉ P.support) (x : Fiber X a) : x = 0 := by
  exact funext fun t : PLift (a ∈ P.support) => (h t.down).elim

def coeff (a : I) : Fiber X a →ₗ[k] k :=
  if h : a ∈ P.support then LinearMap.proj ⟨h⟩ else 0

theorem coeff_v {a : I} (h : a ∈ P.support) : P.coeff a (P.v a) = 1 := by
  rw [coeff,dite_eq_left h]; rfl

theorem span (a : I) (x : Fiber X a) : P.coeff a x • P.v a = x := by
  by_cases h : a ∈ P.support
  · rw [coeff,dite_eq_left h]
    funext t
    change x ⟨h⟩ * 1 = x t
    rw [mul_one,Subsingleton.elim (⟨h⟩ : PLift (a ∈ P.support)) t]
  · rw [P.off h x]; simp

variable [Fintype M]

def cross (Y : GradedVec k I) : N.tensor X Y ⟶ N.tensor Y X :=
  hom fun c => N.desc X Y c fun a b u =>
    (P.coeff a).smulRight (P.R a b c • (N.pure Y X b (P.σ b a) c u).flip (P.v _))

def back (Y : GradedVec k I) : N.tensor Y X ⟶ N.tensor X Y :=
  hom fun c => N.desc Y X c fun b a u =>
    ((P.coeff a).smulRight ((P.R (P.σ b a) b c)⁻¹ • N.pure X Y (P.σ b a) b c u (P.v _))).flip

theorem cross_v (Y : GradedVec k I) (a b c : I) (ha : a ∈ P.support) (y : Fiber Y b) {u : M} :
    component (P.cross Y) c (N.pure X Y a b c u (P.v a) y) =
      P.R a b c • N.pure Y X b (P.σ b a) c u y (P.v _) := by
  by_cases h : N.allows a b c u = true
  · simp [cross,h,P.coeff_v ha]
  · have h' := h
    rw [P.channel a ha b c u] at h'
    simp [pure,h,h']

theorem back_v (Y : GradedVec k I) (b a c : I) (ha : a ∈ P.support) (y : Fiber Y b) {u : M} :
    component (P.back Y) c (N.pure Y X b a c u y (P.v a)) =
      (P.R (P.σ b a) b c)⁻¹ • N.pure X Y (P.σ b a) b c u (P.v _) y := by
  by_cases h : N.allows b a c u = true
  · simp [back,h,P.coeff_v ha]
  · have h' : ¬ N.allows (P.σ b a) b c u = true := by
      rwa [P.channel _ (P.mem b a ha),P.invol]
    simp [pure,h,h']

def iso (Y : GradedVec k I) : N.tensor X Y ≅ N.tensor Y X where
  hom := P.cross Y
  inv := P.back Y
  hom_inv_id := by
    apply hom_ext; intro c
    apply N.tensor_ext; intro a b u h x y
    by_cases ha : a ∈ P.support
    · rw [← P.span a x]
      simp only [component_comp,component_id,map_smul,LinearMap.smul_apply,
        P.cross_v Y a b c ha,P.back_v Y b _ c (P.mem b a ha),P.invol,smul_smul]
      rw [mul_inv_cancel₀ (P.nz a ha b c h),mul_one]
      exact congrArg (fun i => P.coeff a x • N.pure X Y i b c u (P.v i) y) (P.invol b a)
    · simp [P.off ha x]
  inv_hom_id := by
    apply hom_ext; intro c
    apply N.tensor_ext; intro b a u h y x
    by_cases ha : a ∈ P.support
    · have h' : N.allows (P.σ b a) b c u := by rwa [P.channel _ (P.mem b a ha),P.invol]
      rw [← P.span a x]
      simp only [component_comp,component_id,map_smul,
        P.back_v Y b a c ha,P.cross_v Y _ b c (P.mem b a ha),smul_smul]
      rw [inv_mul_cancel₀ (P.nz _ (P.mem b a ha) b c h'),mul_one]
      exact congrArg (fun i => P.coeff a x • N.pure Y X b i c u y (P.v i)) (P.invol b a)
    · simp [P.off ha x]

theorem naturality {Y Z : GradedVec k I} (f : Y ⟶ Z) :
    N.tensorHom (𝟙 X) f ≫ P.cross Z = P.cross Y ≫ N.tensorHom f (𝟙 X) := by
  apply N.tensor_hom_ext
  intro a b c _ x y
  by_cases ha : a ∈ P.support
  · rw [← P.span a x]
    simp only [component_comp,tensorHom_pure,component_id,map_smul,LinearMap.smul_apply,
      P.cross_v _ a b c ha]
  · simp [P.off ha x]

end MonomialCrossing
end CatLib.FusionMultiplicity.Rules

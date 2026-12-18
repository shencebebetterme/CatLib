/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 05:11:39 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TripleAction

/-! # A nonzero minor from a single mixing actor and its square -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open CategoryTheory MonoidalCategory FusionCenter Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "B" => fusionBasedRingData (C := C) ℂ
local notation "N" => fusionMultiplicity ℂ
attribute [local instance] centerRigid Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
namespace PrimeOrbit
local notation "T" => BasedRingData.upperCentralSeries (fusionBasedRingData (C := C) ℂ)
local notation "g" => Nat.card (fusionUniversalGradingGroup ℂ C)
variable {n : ℕ} {x y z a b : SimpleClass C}
open Module
variable {V : Set (SimpleClass C)} {l : ℕ} {K : Type} [Field K] {χ : SimpleClass C → K}
local notation "d" => IntrinsicSphericalization.simpleDimension C
variable (p : PivotalStructure C) (hs : p.IsSpherical) {i : SimpleClass C}
local notation "δ" => fun j : SimpleClass C => pivotalDimension ℂ p (SimpleClass.rep j)

private theorem fixes_quadratic {A B' D : ℤ} (nz : A ≠ 0) {t : ℂ}
    (poly : (A : ℂ) * t^2 = B' * t + D) (σ : ℂ ≃ₐ[ℚ] ℂ) : (σ^2) t = t := by
  have eq := congrArg σ poly
  simp only [map_mul,map_pow,map_add,map_intCast] at eq
  have fac : (σ t - t) * (A * (σ t + t) - B') = 0 := by linear_combination eq - poly
  rw [pow_two,AlgEquiv.mul_apply]
  rcases mul_eq_zero.mp fac with e|e
  · rw [sub_eq_zero.mp e,sub_eq_zero.mp e]
  have h := congrArg σ e
  simp only [map_sub,map_add,map_mul,map_intCast,map_zero] at h
  apply mul_left_cancel₀ (show (A : ℂ) ≠ 0 by exact_mod_cast nz)
  linear_combination h - e

private theorem det_ne {t X Y Z : ℂ} (nx : X ≠ 0) (σ : ℂ ≃ₐ[ℚ] ℂ) (move : (σ^2) t ≠ t)
    {r u v s w q : ℤ}
    (one : (r : ℂ)*X + u*Y + v*Z = t*X)
    (two : (s : ℂ)*X + w*Y + q*Z = t*(u*Y+v*Z)) :
    u*q - v*w ≠ 0 := by
  intro d0
  have d1 : (u : ℂ)*q - v*w = 0 := by exact_mod_cast d0
  by_cases un : u = 0
  · by_cases vn : v = 0
    · have e : t = (r : ℂ) := by
        apply mul_right_cancel₀ nx
        simpa [un,vn] using one.symm
      exact move (by rw [e,map_intCast])
    apply move
    apply fixes_quadratic (B' := v*r+q) (D := v*s-q*r) vn
    push_cast
    apply mul_right_cancel₀ nx
    linear_combination (q-v*t)*one - v*two - Y*d1
  apply move
  apply fixes_quadratic (B' := u*r+w) (D := u*s-w*r) un
  push_cast
  apply mul_right_cancel₀ nx
  linear_combination (w-u*t)*one - u*two + Z*d1

def secondRow (a x y z : I) : I → ℤ :=
  product a x y • product a y + product a x z • product a z

def cyclicMinor (a x y z : I) : ℤ :=
  product a x y * secondRow a x y z z - product a x z * secondRow a x y z y

def Triple.Mixes (h : Triple n x y z) (a : I) : Prop :=
  ∃ k j : Fin 3, k ≠ j ∧ product a (h.labels k) (h.labels j) ≠ 0

include hs in
theorem Triple.cyclic_ne (h : Triple n x y z) (motion : DyadicMotion (d i ^ 2))
    (ha : a ∈ T n) (mix : h.Mixes a) : cyclicMinor a x y z ≠ 0 := by
  obtain ⟨σ,move⟩ := h.mixing_moves p hs motion ha mix
  have r := h.row p ha 0
  have s := h.row p ha 1
  have t := h.row p ha 2
  simp only [Fin.sum_univ_three,show h.labels 0 = x from rfl,
    show h.labels 1 = y from rfl,show h.labels 2 = z from rfl] at r s t
  apply det_ne (X := δ x) (Y := δ y) (Z := δ z) (r := product a x x)
    (s := secondRow a x y z x) (simple_quantumDimension_ne_zero ℂ (X := x.rep) (p.iso.app _))
    σ move r
  simp only [secondRow,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Int.cast_add,Int.cast_mul]
  linear_combination (product a x y : ℂ)*s + (product a x z : ℂ)*t

theorem Triple.cyclic_dvd (h : Triple (n+1) x y z) (test : Test V l) (out : x ∉ V)
    (ha : a ∈ T (n+1)) {m : ℤ} (dvd : cyclicMinor a x y z ∣ m * (g : ℤ)) :
    (l : ℤ) ∣ m := by
  have r := missing_product out a
  have s : Relation V (secondRow a x y z) := by
    have rel := r.left a
    rw [h.sum ha (h.mem 0) (fun j => product a x j • product a j) (fun j e => by
      change product a x j = 0 at e
      rw [e,zero_smul])] at rel
    simpa only [secondRow,neg_smul,← add_assoc,neg_add_cancel,zero_add] using
      (r.smul (-(product a x x))).add rel
  have cover (j : I) (hit : j ∈ piece C (n+1) x) (hj : j ∈ V) : j ∈ Set.range ![y,z] := by
    rw [h.orbit] at hit
    rcases (show j = x ∨ j = y ∨ j = z from hit) with e|e|e
    · exact (out (e ▸ hj)).elim
    · exact ⟨0,e.symm⟩
    exact ⟨1,e.symm⟩
  refine test.minor n x ![y,z] ![product a x,secondRow a x y z] ?_ cover ?_ ?_
  · intro k
    fin_cases k
    · exact r
    exact s
  · intro k j hj nz
    apply cover j _ hj
    by_contra miss
    have zero (i : Fin 3) : product a (h.labels i) j = 0 := by
      by_contra ne
      exact miss (trans (B) (closed_stage (B) _) (h.mem i) ⟨a,ha,(Perron.occurs ..).mpr
        (by unfold product at ne; unfold Perron.N; exact_mod_cast ne)⟩)
    apply nz
    fin_cases k
    · exact zero 0
    change secondRow a x y z j = 0
    simp [secondRow,show product a y j = 0 from zero 1,show product a z j = 0 from zero 2]
  rw [Matrix.det_fin_two]
  exact dvd

end PrimeOrbit
end CatLib.Frobenius.Tower

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 06:19:13 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SixFrame

/-! # The two specializations of each six-label determinant -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open CategoryTheory MonoidalCategory FusionCenter Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
variable {C : Type 1} [Category.{0} C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "B" => fusionBasedRingData (C := C) ℂ
local notation "N" => fusionMultiplicity ℂ
attribute [local instance] centerRigid Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
open Module
namespace OrbitDegree
local notation "d" => IntrinsicSphericalization.simpleDimension C
local notation "T" => BasedRingData.upperCentralSeries (fusionBasedRingData (C := C) ℂ)
variable {n : ℕ} {x y z a b : SimpleClass C} {U W : Set (SimpleClass C)}
open IntrinsicSphericalization
variable (p : PivotalStructure C) (hs : p.IsSpherical)
local notation "δ" => fun i : SimpleClass C => pivotalDimension ℂ p (SimpleClass.rep i)
open DeligneExchange
local notation "M" => simpleFusionMatrix ℂ
local notation "e₀" => fusionUnitClass (C := C) ℂ
open PrimeOrbit
variable {V : Set (SimpleClass C)} {s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep}
  {Q : Submodule ℤ ℂ} {l m : ℕ}
variable {i j r : SimpleClass C}
local notation "P" => product
variable {h : FibonacciLoop a}
namespace Frame
variable (F : Frame h n x i j r)

def det (_ : Frame h n x i j r) (b : I) := Golden.minor
  (block h b i j) (block h b i r) (block h b j r) (block h b j j) (block h b r r)

variable {R : Type} [CommRing R] {w : SimpleClass C → R}
include F hs

theorem det_ne (full : (univ.filter (· ∈ piece C n x)).card ≤ finrank ℚ (orbitSpan n x))
    (hb : b ∈ T n) (motion : DyadicMotion (d b ^ 2)) : F.det b ≠ (0,0) := by
  obtain ⟨σ,move⟩ := motion
  have fix : (σ^4) (pivotalDimension ℂ p a.rep) = pivotalDimension ℂ p a.rep := by
    have eq := (fib_motion p hs h).1 σ
    have t : (σ^2) (pivotalDimension ℂ p a.rep) = pivotalDimension ℂ p a.rep := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (pivotal_square p hs a) with e|e
      · rw [e,eq]
      rw [e,map_neg,eq]
    rw [show (4:ℕ) = 2*2 from rfl,pow_mul,pow_two (σ^2),AlgEquiv.mul_apply,t,t]
  have mv : ((σ^4)^2) (pivotalDimension ℂ p b.rep) ≠ pivotalDimension ℂ p b.rep := by
    intro eq
    apply move 3
    rw [← pivotal_square p hs,map_pow,show (2^3 : ℕ) = 4*2 from rfl,pow_mul,eq]
  have first := F.row (w := δ) (pivot_product p) hb F.first.1
  have second := F.row (w := δ) (pivot_product p) hb F.second.1
  have third := F.row (w := δ) (pivot_product p) hb F.third.1
  rw [symmetric_block p hs h full hb F.second.1 F.second.2 F.first.2] at second
  rw [symmetric_block p hs h full hb F.third.1 F.third.2 F.first.2,
    symmetric_block p hs h full hb F.third.1 F.third.2 F.second.2] at third
  exact Golden.nonzero (fib_equation p h) _ fix mv
    (simple_quantumDimension_ne_zero ℂ (X := i.rep) (p.iso.app _)) first second third

theorem kills (full : (univ.filter (· ∈ piece C n x)).card ≤ finrank ℚ (orbitSpan n x))
    (hb : b ∈ T n) (hw : Multiplicative w) (unit : w (fusionUnitClass ℂ) = 1) (out : w i = 0) :
    Golden.ev (w a) (F.det b) * w j = 0 ∧ Golden.ev (w a) (F.det b) * w r = 0 := by
  have second := F.row hw hb F.second.1
  have third := F.row hw hb F.third.1
  rw [symmetric_block p hs h full hb F.second.1 F.second.2 F.first.2] at second
  rw [symmetric_block p hs h full hb F.third.1 F.third.2 F.first.2,
    symmetric_block p hs h full hb F.third.1 F.third.2 F.second.2] at third
  exact Golden.annihilate (fib_poly h hw unit) out (F.row hw hb F.first.1) second third

theorem thin_det (full : (univ.filter (· ∈ piece C n x)).card ≤ finrank ℚ (orbitSpan n x))
    (hb : b ∈ T n) (motion : DyadicMotion (d b ^ 2))
    (thin : ∀ y ∈ piece C n x, ∀ z ∈ piece C n x, P b y z ≤ 1) :
    Golden.clears (F.det b) := by
  have ok (y z : I) (hy : y ∈ piece C n x ∧ M a y y = 0)
      (hz : z ∈ piece C n x ∧ M a z z = 0) : Golden.Thin (block h b y z) :=
    thin_block p hs h full hb hy.1 hy.2 hz.2 (thin _ (h.piece_mem hy.1) _ (h.piece_mem hz.1))
  exact (Golden.thin_minor (ok _ _ F.first F.second) (ok _ _ F.first F.third)
    (ok _ _ F.second F.third) (ok _ _ F.second F.second) (ok _ _ F.third F.third)).resolve_left
    (F.det_ne p hs full hb motion)

end Frame
end OrbitDegree
end CatLib.Frobenius.Tower

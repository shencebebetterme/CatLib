/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 07:15:59 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.OrbitDenominatorIdeal

/-! # Changing the base point in an orbit

The ratio of two normalized squared norms is the square of the
ratio of their denominator ideals. All ideals live in the same
stage field, even when the dimensions themselves do not.
-/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower.OrbitDegree
open CategoryTheory MonoidalCategory FusionCenter Finset Module
open IntrinsicSphericalization BalancedCover IntermediateField
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "B" => fusionBasedRingData (C := C) ℂ
local notation "d" => IntrinsicSphericalization.simpleDimension C
local notation "T" => BasedRingData.upperCentralSeries (B)
local notation "M" => signedCoefficient C
local notation "O" n:arg x:arg => univ.filter (· ∈ piece C n x)
local notation "K" n:arg => dimField (T n)
local notation "A" => ℂ ≃ₐ[ℚ] ℂ
variable {n : ℕ} {x y a : SimpleClass C} {s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep}


open Residue
open scoped NumberField
local notation "hu" => And.right (fusionBasedRingData_isFusion (C := C) ℂ)
local notation "h" => relativeMass (B) (hu)
local notation "k" => orbitIndex (B)
local notation "D" => categoricalDimOfIso ℂ


theorem Clears.transfer {L P : Ideal (𝓞 (K n))} (cx : Clears n x L) (cy : Clears n y P)
    (hy : y ∈ piece C n x) {u : 𝓞 (K n)} (hu' : u ∈ L) :
    ∃ v ∈ P, emb (K n) v = emb (K n) u * (d y / d x) := by
  obtain ⟨v,hv⟩ := (scaled_divides hy u).mpr ((cx u).mp hu' y hy)
  have e := congrArg (emb (K n)) hv
  rw [map_mul,map_mul,scaled_norm_val,scaled_val] at e
  have ny := (signed_weights C).nonzero y
  have nx := (signed_weights C).nonzero x
  have rn := relative_ne n x
  have eq : emb (K n) v = emb (K n) u * (d y / d x) := by
    field_simp at e ⊢
    exact e.symm
  refine ⟨v,(cy v).mpr fun z hz => ?_,eq⟩
  rw [eq,mul_assoc,mul_comm (d y / d x),div_mul_div_cancel₀ ny]
  rw [(piece_eq_iff ..).mpr hy] at hz
  exact (cx u).mp hu' z hz

theorem Clears.transport {L P : Ideal (𝓞 (K n))} (cx : Clears n x L) (cy : Clears n y P)
    (hy : y ∈ piece C n x) :
    L * Ideal.span {scaledProduct hy} = P * Ideal.span {scaledNorm n x} := by
  ext t
  rw [Ideal.mem_mul_span_singleton,Ideal.mem_mul_span_singleton]
  have hx := (piece_eq_iff n x y).mp ((piece_eq_iff ..).mpr hy).symm
  have ny := (signed_weights C).nonzero y
  have nx := (signed_weights C).nonzero x
  constructor
  · rintro ⟨u,hu',rfl⟩
    obtain ⟨v,hv,eq⟩ := cx.transfer cy hy hu'
    refine ⟨v,hv,injective (K n) ?_⟩
    rw [map_mul,map_mul,eq,scaled_norm_val,scaled_val]
    field_simp
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨u,hu',eq⟩ := cy.transfer cx hx hv
    refine ⟨u,hu',injective (K n) ?_⟩
    rw [map_mul,map_mul,eq,scaled_norm_val,scaled_val]
    field_simp

theorem Clears.cross {L P : Ideal (𝓞 (K n))} (cx : Clears n x L) (cy : Clears n y P)
    (hy : y ∈ piece C n x) :
    L ^ 2 * Ideal.span {scaledNorm n y} = P ^ 2 * Ideal.span {scaledNorm n x} := by
  let : NumberField (K n) := { to_finiteDimensional := finite_stage C n }
  have ne : Ideal.span {scaledNorm n x} ≠ (0 : Ideal (𝓞 (K n))) := by
    intro hz
    rw [Ideal.zero_eq_bot] at hz
    have z : scaledNorm n x = 0 := Ideal.span_singleton_eq_bot.mp hz
    exact scaled_norm_ne n x (by rw [z,map_zero])
  have pair : scaledProduct hy ^ 2 = scaledNorm n y * scaledNorm n x := by
    apply injective (K n)
    rw [map_pow,map_mul,scaled_val,scaled_norm_val,scaled_norm_val,relative_same hy]
    ring
  have eq := congrArg (· ^ 2) (cx.transport cy hy)
  rw [mul_pow,mul_pow, sq (Ideal.span {scaledProduct hy}),
    Ideal.span_singleton_mul_span_singleton,← sq,pair,
    ← Ideal.span_singleton_mul_span_singleton,sq (Ideal.span {scaledNorm n x}),
    ← mul_assoc,← mul_assoc] at eq
  exact mul_right_cancel₀ ne eq

/-- All principal diagonals have the same residual ideal in one orbit. -/
theorem orbit_factorization (n : ℕ) (x : I) :
    ∃ F : Ideal (𝓞 (K n)), ∀ y ∈ piece C n x, ∃ L : Ideal (𝓞 (K n)),
      Clears n y L ∧ Ideal.span {scaledNorm n y} = L ^ 2 * F := by
  let : NumberField (K n) := { to_finiteDimensional := finite_stage C n }
  obtain ⟨P,⟨F,eq⟩,cx⟩ := denominator_ideal n x
  have ne : P ^ 2 ≠ 0 := by
    intro z
    rw [z,zero_mul,Ideal.zero_eq_bot] at eq
    have e : scaledNorm n x = 0 := Ideal.span_singleton_eq_bot.mp eq
    exact scaled_norm_ne n x (by rw [e,map_zero])
  refine ⟨F,fun y hy => ?_⟩
  obtain ⟨L,_,cy⟩ := denominator_ideal n y
  refine ⟨L,cy,mul_left_cancel₀ ne ?_⟩
  rw [cx.cross cy hy,eq,mul_left_comm]

/-- Absolute field norm of the squared norm divided by the relative mass. -/
def normSize (n : ℕ) (x : I) : ℕ := (Algebra.norm ℤ (scaledNorm n x)).natAbs

theorem normSize_ne (n : ℕ) (x : I) : normSize n x ≠ 0 := by
  let : NumberField (K n) := { to_finiteDimensional := finite_stage C n }
  apply Int.natAbs_ne_zero.mpr
  apply (Algebra.norm_ne_zero_iff).mpr
  intro zero
  exact scaled_norm_ne n x (by rw [zero,map_zero])

def Family (n : ℕ) (x : I) (c : ℕ) (m : I → ℕ) : Prop :=
  ∀ y ∈ piece C n x, normSize n y = m y ^ 2 * c ∧
    ∀ z ∈ piece C n y, IsIntegral ℤ ((m y : ℂ) * (d z / d y))

theorem norm_family (n : ℕ) (x : I) : ∃ c m, Family n x c m := by
  let : NumberField (K n) := { to_finiteDimensional := finite_stage C n }
  obtain ⟨F,fac⟩ := orbit_factorization n x
  choose! L clear eq using fac
  refine ⟨Ideal.absNorm F,fun y => Ideal.absNorm (L y),fun y hy => ⟨?_,?_⟩⟩
  · rw [normSize,← Ideal.absNorm_span_singleton,eq y hy,map_mul,map_pow]
  · intro z hz
    have t := (clear y hy _).mp (Ideal.absNorm_mem (L y)) z hz
    rwa [map_natCast] at t

end CatLib.Frobenius.Tower.OrbitDegree

/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:33:36 +08:00
-/
module

public import CatLib.Classification.RankFive.Cubic.Perron

/-! # The two rows outside the cubic orbit

Their codegrees lie in the real cubic field, but each of them has at most
two conjugates. This forces both codegrees to be positive integers. -/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.Cubic
open CategoryTheory MonoidalCategory IntrinsicSphericalization CharacterProjector CyclicCubic
open InducedUnit Frobenius.Tower.OrbitDegree
open scoped Classical ComplexConjugate
attribute [local instance] dimensionField_finite dimensionField_isAbelianGalois
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "R" => (GrothendieckRing C →+* ℂ)
local notation "G" => (ℂ ≃ₐ[ℚ] ℂ)
local notation "d" => (Complex.ofRealHom.comp (fusionFPCharacter (C := C) ℂ))
local notation "D" => (fusionGlobalFPDim (C := C) ℂ : ℂ)
local notation "K" => dimensionField C

/-- A pair of rows complementary to the Perron orbit, with ordered codegrees. -/
structure Rows (C : Type*) [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)] where
  F : Frame (dimensionField C)
  χ : GrothendieckRing C →+* ℂ
  ψ : GrothendieckRing C →+* ℂ
  ne : χ ≠ ψ
  outside : ∀ ω : GrothendieckRing C →+* ℂ, (∀ i, ω ≠ perron F i) ↔ ω = χ ∨ ω = ψ
  r : ℕ
  t : ℕ
  first : dualCodegree χ = r
  second : dualCodegree ψ = t
  sorted : r ≤ t

namespace Rows

private theorem closed (pu : IsPseudoUnitary C) (F : Frame K) {ω : R}
    (h : ∀ i, ω ≠ perron F i) (τ : G) : ∀ i, τ.toRingHom.comp ω ≠ perron F i := by
  intro i eq
  obtain ⟨j,hj⟩ := perron_closed F pu τ.symm i
  apply h j
  rw [← hj,← eq]
  ext x
  exact (τ.symm_apply_apply (ω _)).symm

private theorem codegree (F : Frame K) (χ ψ : R)
    (paired : ∀ τ : G, τ.toRingHom.comp χ = χ ∨ τ.toRingHom.comp χ = ψ) :
    ∃ n : ℕ, dualCodegree χ = n := by
  let z := dualCodegree χ
  have hz : z ∈ K := ordinaryCodegree_conjugate_mem_dimensionField χ 1
  have orbit (τ : G) : τ z = z ∨ τ z = dualCodegree ψ := by
    change τ.toRingHom z = _ ∨ τ.toRingHom z = _
    unfold z
    rw [← dualCodegree_comp]
    exact (paired τ).imp (congrArg dualCodegree) (congrArg dualCodegree)
  have fixed : F.σ z = z := by
    rcases orbit F.σ with h|h
    · exact h
    rcases orbit (F.σ * F.σ) with e|e
    · exact (congrArg F.σ e).symm.trans (F.third hz)
    · exact F.σ.injective (e.trans h.symm)
  obtain ⟨n,hn⟩ := F.fixed_int hz (ordinaryCodegree_isDNumber χ).choose fixed
  have pos : 0 < (n : ℝ) := by
    simpa only [← hn,Complex.intCast_re] using (show 0 < z.re from dualCodegree_positive χ)
  have nonneg : 0 ≤ n := by exact_mod_cast pos.le
  refine ⟨n.toNat,hn.symm.trans ?_⟩
  rw [← Int.cast_natCast,Int.toNat_of_nonneg nonneg]

theorem nonempty [Fintype (GrothendieckRing C →+* ℂ)] (full : Fintype.card R = 5)
    (pu : IsPseudoUnitary C) (deg : Module.finrank ℚ K = 3) : Nonempty (Rows C) := by
  obtain ⟨F⟩ := frame deg
  let S := Finset.univ.image (perron F)
  have card : Sᶜ.card = 2 := by
    rw [Finset.card_compl,full,Finset.card_image_of_injective _ (perron_injective F pu),
      Finset.card_univ,Fintype.card_fin]
  obtain ⟨χ,ψ,ne,complement⟩ := Finset.card_eq_two.mp card
  have out (ω : R) : (∀ i, ω ≠ perron F i) ↔ ω = χ ∨ ω = ψ := by
    have w : (∀ i, ω ≠ perron F i) ↔ ω ∈ Sᶜ := by simp [S,eq_comm]
    rw [w,complement]
    simp
  obtain ⟨r,hr⟩ := codegree F χ ψ fun τ =>
    (out _).mp (closed pu F ((out χ).mpr (.inl rfl)) τ)
  obtain ⟨t,ht⟩ := codegree F ψ χ fun τ =>
    ((out _).mp (closed pu F ((out ψ).mpr (.inr rfl)) τ)).symm
  rcases le_total r t with h|h
  · exact ⟨F,χ,ψ,ne,out,r,t,hr,ht,h⟩
  · exact ⟨F,ψ,χ,ne.symm,fun ω => (out ω).trans or_comm,t,r,ht,hr,h⟩

variable (P : Rows C)

theorem paired (pu : IsPseudoUnitary C) (τ : G) :
    τ.toRingHom.comp P.χ = P.χ ∨ τ.toRingHom.comp P.χ = P.ψ :=
  (P.outside _).mp (closed pu P.F ((P.outside _).mpr (.inl rfl)) τ)

theorem paired' (pu : IsPseudoUnitary C) (τ : G) :
    τ.toRingHom.comp P.ψ = P.ψ ∨ τ.toRingHom.comp P.ψ = P.χ :=
  ((P.outside _).mp (closed pu P.F ((P.outside _).mpr (.inr rfl)) τ)).symm

theorem positive : 0 < P.r ∧ 0 < P.t := by
  have a := dualCodegree_positive P.χ
  rw [P.first,Complex.natCast_re] at a
  have b : 0 < P.r := by exact_mod_cast a
  exact ⟨b,b.trans_le P.sorted⟩

/-- Split any character sum according to the two Galois-stable blocks. -/
theorem sum [Fintype (GrothendieckRing C →+* ℂ)] (pu : IsPseudoUnitary C)
    {A : Type*} [AddCommMonoid A] (f : R → A) :
    ∑ ω : R, f ω = (∑ i : Fin 3, f (perron P.F i)) + (f P.χ + f P.ψ) := by
  let S := Finset.univ.image (perron P.F)
  have w : Sᶜ = {P.χ,P.ψ} := by
    ext ω
    simpa [S,eq_comm] using P.outside ω
  rw [← Finset.sum_add_sum_compl S f,w,Finset.sum_pair P.ne]
  rw [Finset.sum_image (perron_injective P.F pu).injOn]

end Rows

end CatLib.RankFive.Cubic

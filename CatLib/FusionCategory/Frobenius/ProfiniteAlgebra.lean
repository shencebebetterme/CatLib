/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 19:43:40 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FiniteCoefficientPlace

/-! # Continuous profinite actions in finite-dimensional algebras -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion External.Companion.Weights Module Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


variable {A G : Type} [Ring A] [Algebra ℂ A] [FiniteDimensional ℂ A] [Group G]
    [Group.FG G] {ℓ : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}

theorem generator_test {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (σ : Representation ℂ G V) :
    ∃ S : Set ℂ, S.Finite ∧ ∀ (ℓ : ℕ) [Fact ℓ.Prime] (κ : ℂ ≃+* PadicAlgCl ℓ),
      (∀ x ∈ S, ‖κ x‖ ≤ 1) → PlaceBounded κ.toRingHom σ := by
  obtain ⟨D,gen,fin⟩ := Monoid.fg_iff.mp (Group.fg_iff_monoid_fg.mp (inferInstance : Group.FG G))
  let b := Module.finBasis ℂ V
  let e := LinearMap.toMatrixAlgEquiv b
  have : Finite D := fin.to_subtype
  let S := range fun i : D × Fin (finrank ℂ V) × Fin (finrank ℂ V) =>
    e (σ i.1) i.2.1 i.2.2
  refine ⟨S,finite_range _,fun ℓ _ κ h => ?_⟩
  have small (g : G) : ∀ i j, ‖κ (e (σ g) i j)‖ ≤ 1 := by
    have hg : g ∈ Submonoid.closure D := gen.symm ▸ Submonoid.mem_top _
    induction hg using Submonoid.closure_induction with
    | mem a m => exact fun i j => h _ ⟨(⟨a,m⟩,i,j),rfl⟩
    | one =>
      intro i j
      rw [map_one,map_one,Matrix.one_apply]
      split <;> simp
    | mul a b _ _ ha hb =>
      intro i j
      rw [map_mul,map_mul,Matrix.mul_apply,map_sum]
      apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
      intro k _
      rw [map_mul,norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hb k j)).trans (ha i k)
  apply PlaceBounded.of_tests (entry b) (entry_separates b)
  rintro ⟨i,j⟩
  refine ⟨1,fun g => ?_⟩
  have t := small g i j
  rw [show e = LinearMap.toMatrixAlgEquiv b from rfl,LinearMap.toMatrixAlgEquiv_apply] at t
  exact t

theorem test_algebra (σ : G →* A) :
    ∃ S : Set ℂ, S.Finite ∧ ∀ (ℓ : ℕ) [Fact ℓ.Prime] (κ : ℂ ≃+* PadicAlgCl ℓ),
      (∀ x ∈ S, ‖κ x‖ ≤ 1) → PlaceBounded κ.toRingHom σ := by
  obtain ⟨S,fin,h⟩ := generator_test ((Algebra.lmul ℂ A).toMonoidHom.comp σ)
  refine ⟨S,fin,fun ℓ t κ b => ?_⟩
  have d := (h ℓ κ b).map (LinearMap.applyₗ (R := ℂ) (1 : A))
  change PlaceBounded κ.toRingHom (fun g => σ g * 1) at d
  simpa only [mul_one] using d

theorem extend_algebra (σ : G →* A) (b : PlaceBounded κ.toRingHom σ) :
    ∃ τ : completion G →* A, PlaceContinuous κ.toRingHom τ ∧ ∀ g, τ (incl _ g) = σ g := by
  let μ := Algebra.lmul ℂ A
  obtain ⟨T,c,h⟩ := extend_bounded κ (μ.toMonoidHom.comp σ) (b.map μ.toLinearMap)
  have d (g) (a : A) : T (incl _ g) a = σ g * a :=
    LinearMap.congr_fun (DFunLike.congr_fun h g) a
  have ct (a : A) : PlaceContinuous κ.toRingHom (fun g => T g a) :=
    PlaceContinuous.map c (LinearMap.applyₗ a)
  have e (g) (a : A) : T g a = T g 1 * a :=
    (ct a).dense_ext ((ct 1).map (LinearMap.mulRight ℂ a)) (incl_dense _)
      (fun x => by change T _ a = T _ 1 * a; rw [d,d,mul_one]) g
  let τ : completion G →* A := {
    toFun g := T g 1
    map_one' := by rw [map_one T]; rfl
    map_mul' g h := by rw [map_mul,End.mul_apply,e] }
  exact ⟨τ,ct 1,fun g => (d g 1).trans (mul_one _)⟩

theorem bounded_two {B H : Type} [Ring B] [Algebra ℂ B] [FiniteDimensional ℂ B] [Group H]
    [Group.FG H] (σ : G →* A) (τ : H →* B) :
    ∃ (ℓ : ℕ) (_ : Fact ℓ.Prime) (κ : ℂ ≃+* PadicAlgCl ℓ),
      PlaceBounded κ.toRingHom σ ∧ PlaceBounded κ.toRingHom τ := by
  obtain ⟨S,s,a⟩ := test_algebra σ
  obtain ⟨D,d,b⟩ := test_algebra τ
  obtain ⟨ℓ,t,κ,h⟩ := BoundedPlace.finite _ (s.union d)
  exact ⟨ℓ,t,κ,a _ _ (fun x m => h x (.inl m)),b _ _ (fun x m => h x (.inr m))⟩


end CatLib.Frobenius.Growth

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 23:06:28 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LiftIso
public import CatLib.FusionCategory.Frobenius.LocalSpecialization

/-! # Separability over a local scalar extension

Connected étale reduction at a rational closed point suffices. We lift
a unit retraction, apply Nakayama for the unit multiplicities and for the
perfect pairing, and normalize the inverse copairing.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.RingExtension
open CategoryTheory MonoidalCategory LinearTensorProduct MonObj Limits Module
open scoped TensorProduct ScalarExtension CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
attribute [local instance] linear monoidalLinear

variable {k : Type*} [Field k] {L : Type*} [CommRing L] [Algebra k L] [IsLocalRing L]
    {C : Type*} [Category* C] [FusionCategory k C] (φ : L →ₐ[k] k)
local notation "D" => ScalarExtension k L C
local notation "F" => reduce C φ

instance : (reduce C φ).ReflectsIsomorphisms where
  reflects f := isIso_of_reduce φ f

theorem generated {X Y : D} (f : X ⟶ Y)
    (hd : Module.finrank k ((F).obj X ⟶ (F).obj Y) = 1) (hn : (F).map f ≠ 0)
    (g : X ⟶ Y) : ∃ a : L, g = a • f := by
  have h : Function.Surjective (LinearMap.toSpanSingleton L _ f) := by
    apply surjective_of_reduction φ
    intro b
    obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_nonzero' _ hn).mp hd ((F).map b)
    refine ⟨algebraMap k L a, ?_⟩
    change (F).map (algebraMap k L a • f) = _
    rw [reduce_smul, φ.commutes]
    exact ha
  obtain ⟨a, ha⟩ := h g
  exact ⟨a, ha.symm⟩

omit [IsLocalRing L] in
theorem map_unit {A : D} [MonObj A] :
    (F).map η[A] = η[(F).obj A] := by
  rw [Functor.obj.η_def]
  exact (Category.id_comp _).symm

variable [BraidedCategory C] {A : ScalarExtension k L C} [MonObj A]

/-- A retraction of the unit over the residue field lifts to an actual
retraction after correcting its value on the unit. -/
theorem lift_retraction (he : IsConnectedEtaleAlgebraObject k ((F).obj A)) :
    ∃ t : A ⟶ 𝟙_ D, η[A] ≫ t = 𝟙 _ := by
  obtain ⟨t, ht⟩ := FiberPairing.exists_retraction k he
  let u : A ⟶ 𝟙_ D := constant t
  have hu : (F).map (η[A] ≫ u) = 𝟙 _ := by
    rw [Functor.map_comp, map_unit, show (F).map u = t from reduce_constant (X := A) (Y := 𝟙_ D) φ t]
    exact ht
  have hi : IsIso ((F).map (η[A] ≫ u)) := by rw [hu]; infer_instance
  have := isIso_of_reflects_iso (η[A] ≫ u) (F)
  exact ⟨u ≫ inv (η[A] ≫ u), by rw [← Category.assoc, IsIso.hom_inv_id]⟩

/-- The local-ring step of Lemma 2.4 for a scalar-extended algebra. -/
theorem separable_of_etale [IsAlgClosed k]
    (detects : ∀ a : L, φ a ≠ 0 → IsUnit a)
    (he : IsConnectedEtaleAlgebraObject k ((F).obj A)) : IsSeparableAlgebraObject A := by
  obtain ⟨t, ht⟩ := lift_retraction φ he
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
  have hn : (F).map (𝟙 (𝟙_ D)) ≠ 0 := by
    rw [CategoryTheory.Functor.map_id]
    exact id_nonzero (𝟙_ C)
  have hu : (F).map η[A] ≠ 0 := by
    intro hz
    apply hn
    rw [← ht, Functor.map_comp, hz, zero_comp]
  refine LocalSeparability.separable_of_conservative_specialization L (F) t ht
    (generated φ η[A] he.2 hu) φ detects
    (generated φ (𝟙 (𝟙_ D)) (finrank_endomorphism_simple_eq_one k (𝟙_ C)) hn) ?_ he
  intro a
  rw [reduce_smul, CategoryTheory.Functor.map_id]

end CatLib.Frobenius.RingExtension

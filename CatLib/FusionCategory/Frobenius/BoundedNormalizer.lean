/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 18:41:40 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FrobeniusPeriod

/-! # Boundedness of the determinant-one normalizer

For an irreducible bounded linear group its normalizer acts boundedly
on the whole endomorphism algebra, by Burnside's theorem. If u has
determinant one, each entry a of u satisfies det(a • u⁻¹) = a^dim.
The entries of a • u⁻¹ are entries of the conjugation action on rank-one
operators. This bounds u itself and avoids any choice of an invariant
lattice or of an eigenbasis.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Module Representation

variable {P V X : Type} [Group P] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {L : Type} [NormedField L] {κ : ℂ →+* L}

theorem PlaceBounded.det {u : X → End ℂ V} (h : PlaceBounded κ u) :
    ∃ C : ℝ, ∀ x, ‖κ (LinearMap.det (u x))‖ ≤ C := by
  classical
  let B := Module.finBasis ℂ V
  let I := Fin (finrank ℂ V)
  choose c hc using fun i j => h (entry B (i,j))
  refine ⟨∑ s : Equiv.Perm I, ‖κ ((s.sign : ℤ) : ℂ)‖ * ∏ i, c (s i) i,fun x => ?_⟩
  rw [← LinearMap.det_toMatrix B,Matrix.det_apply',map_sum]
  apply (norm_sum_le _ _).trans
  refine Finset.sum_le_sum fun s _ => ?_
  rw [map_mul,norm_mul,map_prod,norm_prod]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => by
    rw [LinearMap.toMatrix_apply]
    exact hc (s i) i x)

theorem span_operators (σ : Representation ℂ P V) (irr : σ.IsIrreducible) :
    Submodule.span ℂ (Set.range σ) = ⊤ := by
  have : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ P) σ.asModule
  have hi (U : Submodule ℂ V) (h : ∀ a, ∀ v ∈ U, σ.asAlgebraHom a v ∈ U) :
      U = ⊥ ∨ U = ⊤ := by
    let T : Subrepresentation σ := ⟨U,fun g v hv => by
      simpa only [asAlgebraHom_of] using h (MonoidAlgebra.of ℂ P g) v hv⟩
    rcases eq_bot_or_eq_top T with e|e
    · exact Or.inl (congrArg Subrepresentation.toSubmodule e)
    · exact Or.inr (congrArg Subrepresentation.toSubmodule e)
  rw [← image_eq_span_range]
  exact top_unique ((ActionSpan.dense σ.asAlgebraHom.toRingHom hi).trans
    (Submodule.span_le.mpr fun _ ⟨a,h⟩ => ⟨a,h⟩))

theorem orbit_bound {σ : Representation ℂ P V} (irr : σ.IsIrreducible) (b : PlaceBounded κ σ)
    (u : X → (End ℂ V)ˣ) (normal : ∀ x g, ∃ a, (u x).val * σ g = σ a * (u x).val)
    (T : End ℂ V) : PlaceBounded κ (fun x => (u x).val * T * ((u x)⁻¹).val) := by
  have mem : T ∈ Submodule.span ℂ (Set.range σ) := by rw [span_operators σ irr]; exact trivial
  induction mem using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨g,rfl⟩ := h
    choose a ha using fun x => normal x g
    simp_rw [ha,mul_assoc,Units.mul_inv,mul_one]
    exact b.comp a
  | zero => simp only [mul_zero,zero_mul]; exact .const _
  | add _ _ _ _ ih jh => simp only [mul_add,add_mul]; exact ih.add jh
  | smul c _ _ ih =>
    simp only [Algebra.mul_smul_comm,Algebra.smul_mul_assoc]
    exact ih.map (c • LinearMap.id)

theorem bounded_normalizer {σ : Representation ℂ P V} (irr : σ.IsIrreducible)
    (b : PlaceBounded κ σ) (u : X → (End ℂ V)ˣ)
    (normal : ∀ x g, ∃ a, (u x).val * σ g = σ a * (u x).val)
    (det : ∀ x, LinearMap.det (u x).val = 1) :
    PlaceBounded κ (fun x => (u x).val) := by
  have : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ P) σ.asModule
  apply PlaceBounded.operator
  intro v f
  let a (x : X) := f ((u x).val v)
  have b' : PlaceBounded κ (fun x => a x • ((u x)⁻¹).val) := by
    apply PlaceBounded.operator
    intro w d
    obtain ⟨C,hC⟩ := orbit_bound irr b u normal (d.smulRight v) (f.comp (LinearMap.applyₗ w))
    refine ⟨C,fun x => ?_⟩
    simpa only [a,LinearMap.comp_apply,LinearMap.applyₗ_apply_apply,End.mul_apply,
      LinearMap.smulRight_apply,LinearMap.smul_apply,map_smul,smul_eq_mul,
      mul_comm] using hC x
  obtain ⟨C,hC⟩ := b'.det
  refine ⟨max 1 C,fun x => ?_⟩
  have hi : LinearMap.det ((u x)⁻¹).val = 1 := by
    have e := congrArg (LinearMap.det (M := V) (A := ℂ)) (u x).val_inv
    rwa [map_mul,det,one_mul,map_one] at e
  have e := hC x
  rw [LinearMap.det_smul,hi,mul_one,map_pow,norm_pow] at e
  by_cases h : 1 ≤ ‖κ (a x)‖
  · exact ((le_self_pow₀ h (Module.finrank_pos (R := ℂ) (M := V)).ne').trans e).trans
      (le_max_right _ _)
  exact (not_le.mp h).le.trans (le_max_left _ _)

end CatLib.Frobenius.External.Companion

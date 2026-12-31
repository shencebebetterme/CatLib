/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 17:18:36 +08:00
-/
import integrations.gln.SimpleNormalization
import CatLib.FusionCategory.Frobenius.AdicIrreducible

/-! # A single twist controls the spectrum at omitted places as well -/

noncomputable section
namespace CatLib.Frobenius.Gln
open External.Companion
open PadicSections PadicSections.G PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands ProductFormulaTraceTheory Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

open CommonElement

variable {k K V : Type} [Field k] [Finite k] [Field K] [Algebra k K]
  {ℓ : ℕ} [Fact ℓ.Prime] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {κ : ℂ ≃+* PadicAlgCl ℓ} {ρ τ : Representation ℂ (GK K) V}


theorem order_to_determinant (c : PlaceContinuous κ.toRingHom τ)
    (t : IsOfFinOrder (Matrix.GeneralLinearGroup.det.comp (localSystem c).ρ)) :
    determinantFinite τ := by
  obtain ⟨n,hn,d⟩ := isOfFinOrder_iff_pow_eq_one.mp t
  apply (Polynomial.nthRoots n (1 : ℂ)).toFinset.finite_toSet.subset
  rintro _ ⟨g,rfl⟩
  simp only [Finset.mem_coe,Multiset.mem_toFinset,Polynomial.mem_nthRoots hn]
  apply κ.injective
  rw [map_pow,map_one,← matrixPlace.det]
  exact congrArg Units.val (DFunLike.congr_fun d g)

/-- Purity includes arbitrary lifts of Frobenius, provided the local
inertia image has bounded exponent. -/
theorem normalized_pure (global : B.IsFunField k K) (hl : (ℓ : k) ≠ 0)
    (c : PlaceContinuous κ.toRingHom τ) (pos : 1 ≤ finrank ℂ V)
    (span : Submodule.span (PadicAlgCl ℓ)
      (Set.range fun g => ((localSystem c).ρ g).val) = ⊤)
    (det : IsOfFinOrder (Matrix.GeneralLinearGroup.det.comp (localSystem c).ρ))
    {S : Finset (P k K)} (h : ∀ v ∉ S, ∀ g ∈ (places k K).inertia v, τ g = 1)
    {v : P k K} {r : ℕ} (hr : 0 < r)
    (kill : ∀ g ∈ (places k K).inertia v, τ (g^r) = 1)
    {x : GK K} (hx : x ∈ (places k K).frobenius v) : PureAt τ x := by
  have ir : (localSystem c).IsIrreducibleFiniteOrderDet k :=
    ⟨pos,system_finite c S.finite_toSet h,span,det⟩
  obtain ⟨_,_,_,roots⟩ := companion_of_LC purityMain_LC global hl hl
    (localSystem c) ir (RingHom.id _)
  refine curveTheorems.factors.pure_at global hl c (order_to_determinant c det)
    ⟨h,?_⟩ hr kill hx
  rintro y hy _ ⟨s,hs,g,hg,rfl⟩ z hz
  obtain ⟨a,l,_,b⟩ := roots y (unram_local c (h y hy))
  have e : (matrixPlace V κ (τ g⁻¹)).charpoly.roots = a := l.2 s hs g hg
  rw [matrixPlace.charpoly,(IsAlgClosed.splits _).roots_map] at e
  have m : κ z ∈ a := e ▸ Multiset.mem_map_of_mem κ.toRingHom hz
  simpa using b _ m κ.symm.toRingHom

/-- The determinant normalization leaves inertia unchanged. -/
theorem normalize_action (global : B.IsFunField k K) (hl : (ℓ : k) ≠ 0)
    (Z : ValuationSubringSet K) (few : Z.Finite) (cut : ∃ v ∈ Z, v ≠ ⊤)
    (c : PlaceContinuous κ.toRingHom ρ) (ir : ρ.IsIrreducible)
    (off : ∀ g ∈ InertiaOff₂ Z, ρ g = 1) :
    ∃ (τ : Representation ℂ (GK K) V) (d : PlaceContinuous κ.toRingHom τ) (u : ℂ),
      u ≠ 0 ∧ IsOfFinOrder (Matrix.GeneralLinearGroup.det.comp (localSystem d).ρ) ∧
      Submodule.span (PadicAlgCl ℓ) (Set.range fun g => ((localSystem d).ρ g).val) = ⊤ ∧
      (∀ v : P k K, ∀ g ∈ (places k K).inertia v, ρ g = τ g) ∧
      ∀ (g : GK K) (n : ℕ), ActsAsPowerOnRootsOfUnity (Nat.card k ^ n) g →
        ρ g⁻¹ = u^n • τ g⁻¹ := by
  have : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ (GK K)) ρ.asModule
  have e (g) (hg : g ∈ InertiaOff₂ Z) : (localSystem c).ρ g = 1 := by
    apply Units.ext
    change matrixPlace V κ (ρ g) = 1
    rw [off g hg,map_one]
  obtain ⟨T,z,nz,det,span,eq⟩ := normalize_simple global hl Z few cut
    (localSystem c) e (finrank_pos (R := ℂ) (M := V)) (adicMatrices.span κ ir)
  obtain ⟨τ,d,w⟩ := representation_of_matrices (V := V) κ T.ρ T.cont
  have val : (localSystem d).ρ = T.ρ := MonoidHom.ext fun g => Units.ext (w g)
  have point (g) (n : ℕ) (m : ActsAsPowerOnRootsOfUnity (Nat.card k ^ n) g) :
      ρ g⁻¹ = κ.symm z ^ n • τ g⁻¹ := by
    apply (matrixPlace V κ).injective
    rw [matrixPlace.smul,map_pow,κ.apply_symm_apply,w]
    exact eq g n m
  refine ⟨τ,d,κ.symm z,?_,by rwa [val],by rwa [val],?_,point⟩
  · exact (map_ne_zero_iff _ κ.symm.injective).mpr (norm_pos_iff.mp (by rw [nz]; exact zero_lt_one))
  intro v g hg
  have m := point g 0 (by rw [pow_zero]; exact inert_constants hg)
  rw [pow_zero,one_smul] at m
  have k : ρ g * ρ g⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel,map_one]
  rw [m] at k
  simpa only [mul_assoc,← map_mul τ,inv_mul_cancel,map_one,mul_one,one_mul] using
    congrArg (· * τ g) k

end CatLib.Frobenius.Gln

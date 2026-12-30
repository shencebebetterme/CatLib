/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 22:08:50 +08:00
-/
import integrations.gln.CurveSeries
import integrations.gln.RankinBounds

/-! # Bounds on the point sums of a punctured curve

Apply the L-function weight theorem to a coefficient system pure on
the curve. Its rank or restriction to the curve need not be simple.
The two lists in the answer are the zeros and poles, in that order.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open External.Companion PadicSections PadicSections.G PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands ProductFormulaTraceTheory Module

namespace AffineCurve

variable {A M V : Type} [Group A] [TopologicalSpace A] [Group M] [TopologicalSpace M]
  {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {κ : ℂ ≃+* PadicAlgCl ℓ} {ρ : Representation ℂ A V}
  {i : M →* A} {C : AffineCurve i p}
local notation "L" => PadicAlgCl ℓ

namespace Constants

variable (F : C.Constants)

/-- The sum in degree n relative to the field of constants. -/
def total (f : A → ℂ) (n : ℕ) : ℂ := C.pointSum f (F.r*n) / F.r

theorem local_formula (tf : ProductFormulaTraceTheory.LFunctionRationality)
    (hp : ℓ ≠ p) (c : PlaceContinuous κ.toRingHom ρ)
    (e : FiniteCoefficients κ ρ) (n : ℕ) (hn : 1 ≤ n) :
    F.total (fun g => character ρ g⁻¹) n = κ.symm ((C.localRoots κ ρ).sn (B2.sS C.cut) n) := by
  have r : (F.r : L) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt F.pos)
  apply κ.injective
  rw [total,map_div₀,map_natCast,C.pointSum_place,C.sn_local tf hp c e F n hn,
    κ.apply_symm_apply,mul_div_cancel_left₀ _ r]

theorem expansion (th : CurveTheorems) (hp : ℓ ≠ p) (c : PlaceContinuous κ.toRingHom ρ)
    (e : FiniteCoefficients κ ρ) (pure : C.Pure ρ) :
    ∃ Z P : Multiset ℂ, 0 ∉ Z ∧ (∀ z ∈ Z, ‖z‖ ^ 2 ≤ Nat.card C.k) ∧
      (∀ z ∈ P, ‖z‖ = Nat.card C.k) ∧
      ∀ n : ℕ, 1 ≤ n → F.total (fun g => character ρ g⁻¹) n =
        (P.map (· ^ n)).sum - (Z.map (· ^ n)).sum := by
  obtain ⟨sq,hsq⟩ := IsAlgClosed.exists_pow_nat_eq (Nat.card C.k : L)
    (show 0 < 2 by decide)
  have hl : (ℓ : C.k) ≠ 0 := by
    rw [Ne,CharP.cast_eq_zero_iff C.k p]
    exact fun d => hp (((Nat.prime_dvd_prime_iff_eq Fact.out Fact.out).mp d).symm)
  obtain ⟨Z,P,h,z,p⟩ := (th.weight C.k C.K ℓ sq _ C.global hl hsq
    (C.dual c e) C.cut _ _ (C.is_pure hp c e pure)).1
  refine ⟨Z.map κ.symm,P.map κ.symm,?_,?_,?_,fun n hn => ?_⟩
  · intro m
    obtain ⟨x,hx,eq⟩ := Multiset.mem_map.mp m
    exact h.1 ((map_eq_zero_iff κ.symm κ.symm.injective).mp eq ▸ hx)
  · intro x hx
    obtain ⟨a,ha,rfl⟩ := Multiset.mem_map.mp hx
    exact z a ha
  · intro x hx
    obtain ⟨a,ha,rfl⟩ := Multiset.mem_map.mp hx
    exact p a ha
  rw [F.local_formula th.rational hp c e n hn,h.2 n hn,map_sub]
  simp only [psm,map_multiset_sum,Multiset.map_map,Function.comp_def,map_pow]

variable [T2Space A] [IsTopologicalGroup A] [CompactSpace M] [T2Space M]

theorem trace (hp : ℓ ≠ p) (N : NormalInclusion i) (c : PlaceContinuous κ.toRingHom ρ)
    (e : FiniteCoefficients κ ρ) (n : ℕ) (hn : 1 ≤ n) :
    F.total (fun g => character ρ g⁻¹) n = (Nat.card C.k : ℂ)^n *
      (LinearMap.trace ℂ _ ((C.h0 N ρ F)^n) - LinearMap.trace ℂ _ ((C.h1 N c F)^n)) := by
  rw [total,C.power_trace hp N c e F n hn,F.size,Nat.cast_pow,mul_assoc,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt F.pos))]
  rfl

end Constants
end AffineCurve
end CatLib.Frobenius.Gln

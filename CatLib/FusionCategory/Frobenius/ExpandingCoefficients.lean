/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 03:17:05 +08:00
-/
module
public import CatLib.FusionCategory.Frobenius.PrincipalIterates
public import CatLib.FusionCategory.Frobenius.SpectralScalars

/-! # From spectral estimates to expanding samples
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth.Torus
open Module Filter Topology Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 670000

variable {ℓ : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
variable {H : Type} [AddCommGroup H] [Module ℂ H] [FiniteDimensional ℂ H]
   {T : End ℂ H}

omit [FiniteDimensional ℂ H] in
def coefficients (T : End ℂ H) (l : Dual ℂ H) : H →ₗ[ℂ] Samples where
  toFun v j := l ((T^j) v)
  map_add' _ _ := funext fun _ => by rw [map_add,map_add]; rfl
  map_smul' _ _ := funext fun _ => by rw [map_smul,map_smul]; rfl

theorem positive_coefficients (h : ∀ u, T.HasEigenvalue u → 1 < ‖u‖ ∧ Near κ u)
    (l : Dual ℂ H) (v : H) : coefficients T l v ∈ positive κ := by
  have t : shift.comp (coefficients T l) = (coefficients T l).comp T := by
    apply LinearMap.ext
    intro z
    exact funext fun j => congrArg (fun A : End ℂ H => l (A z)) (pow_succ T j)
  refine Spectrum.cases T (fun z => coefficients T l z ∈ positive κ) ?_
    (by rw [map_zero]; exact Submodule.zero_mem _)
    (fun x y p q => by rw [map_add]; exact Submodule.add_mem _ p q) v
  intro u x m
  by_cases e : x = 0
  · rw [e,map_zero]; exact Submodule.zero_mem _
  obtain ⟨k,n⟩ := h u (Spectrum.value m e)
  exact mem_modes n (priority_pos κ k) (End.mapsTo_genEigenspace_of_comp _ t u ⊤ m)

theorem expanding_powers (h : ∀ u, T.HasEigenvalue u → 1 < ‖u‖)
    (n : ∀ u, T.HasEigenvalue u → ∃ m : ℕ, 0 < m ∧ Near κ (u^m)) :
    ∃ k : ℕ, 0 < k ∧ (∀ u, (T^k).HasEigenvalue u → 1 < ‖u‖ ∧ Near κ u) ∧
      ∀ (l : Dual ℂ H) (v : H), (fun j => l ((T^(k*j)) v)) ∈ positive κ := by
  obtain ⟨k,hk,p⟩ := common_power n
  have a (u) (m : (T^k).HasEigenvalue u) : 1 < ‖u‖ ∧ Near κ u := by
    rw [End.hasEigenvalue_iff_mem_spectrum,spectrum.map_pow_of_pos _ hk] at m
    obtain ⟨x,w,rfl⟩ := m
    rw [← End.hasEigenvalue_iff_mem_spectrum] at w
    exact ⟨by rw [norm_pow]; exact one_lt_pow₀ (h _ w) hk.ne',p _ w⟩
  refine ⟨k,hk,a,fun l v => ?_⟩
  simp_rw [pow_mul]
  exact positive_coefficients a _ _

theorem solve_step (h : ∀ u, T.HasEigenvalue u → 1 < ‖u‖) (x : H) :
    ∃ v : H, T v - v = x := by
  have k : Injective (T-1 : End ℂ H) := by
    rw [← LinearMap.ker_eq_bot]
    by_contra e
    have m : T.HasEigenvalue 1 := by
      rw [End.hasEigenvalue_iff,End.eigenspace_def,one_smul]
      exact e
    simpa using h 1 m
  exact (LinearMap.injective_iff_surjective.mp k) x

theorem positive_steps {w : Samples} (l : Dual ℂ H) (v : H)
    (t : ∀ u, T.HasEigenvalue u → 1 < ‖u‖ ∧ Near κ u)
    (z : w 0 = 0) (s : ∀ j, w (j+1) - w j = l ((T^j) v)) :
    ∃ u ∈ positive κ, ∀ j, w j = u j - u 0 := by
  obtain ⟨y,e⟩ := solve_step (T := T) (fun i m => (t i m).1) v
  refine ⟨_,positive_coefficients t l y,fun j => ?_⟩
  induction j with
  | zero => rw [z,sub_self]
  | succ j ih =>
    have a := s j
    rw [← e,map_sub,map_sub,← End.mul_apply,← pow_succ] at a
    change w (j+1) = l ((T^(j+1)) y) - l ((T^0) y)
    change w j = l ((T^j) y) - l ((T^0) y) at ih
    rw [sub_eq_iff_eq_add.mp a,ih]
    abel

end CatLib.Frobenius.Growth.Torus

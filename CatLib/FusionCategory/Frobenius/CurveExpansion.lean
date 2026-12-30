/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 22:13:17 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.AlternatingRoots

/-! # Cancelling the constant part of a curve point count

Take the trace on the invariant and cohomology spaces. Subtract the
trace contributed by the invariant subrepresentation point by point.
The leading term of the rank-one zeta function cancels the invariant
term, so every scaled H¹ eigenvalue must occur among zeros from the
quotient system or products of zeta zeros with invariant eigenvalues.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Module

/-- An expansion with nonzero poles and an upper bound on squared zero moduli. -/
structure CurveExpansion (q : ℝ) (f : ℕ → ℂ) where
  zeros : Multiset ℂ
  poles : Multiset ℂ
  no_zero : 0 ∉ zeros
  small : ∀ z ∈ zeros, ‖z‖ ^ 2 ≤ q
  no_zero_pole : 0 ∉ poles
  formula : ∀ n : ℕ, 1 ≤ n → f n = (poles.map (· ^ n)).sum - (zeros.map (· ^ n)).sum

namespace CurveExpansion
variable {q : ℝ} {a b : ℕ → ℂ}
  {V W : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

private def times (s t : Multiset ℂ) := s.bind fun x => t.map (x * ·)

private theorem product (s t : Multiset ℂ) (n : ℕ) :
    ((times s t).map (· ^ n)).sum =
      (s.map (· ^ n)).sum * (t.map (· ^ n)).sum := by
  simp only [times,Multiset.map_bind,Multiset.sum_bind,Multiset.map_map,
    Function.comp_def,mul_pow,Multiset.sum_map_mul_left,Multiset.sum_map_mul_right]

private theorem nz {s t : Multiset ℂ} (hs : 0 ∉ s) (ht : 0 ∉ t) : 0 ∉ times s t := by
  intro h
  obtain ⟨x,hx,m⟩ := Multiset.mem_bind.mp h
  obtain ⟨y,hy,e⟩ := Multiset.mem_map.mp m
  rcases mul_eq_zero.mp e with rfl | rfl
  · exact hs hx
  · exact ht hy

theorem cohomology_bound {R : ℝ} (Z : CurveExpansion q a) (Q : CurveExpansion (q*R^2) b)
    (pos : 0 < q) (pole : (q : ℂ) ∈ Z.poles)
    {S : End ℂ V} {T : End ℂ W} (s : ∀ z ∈ S.charpoly.roots, ‖z‖ ≤ R)
    (unit : IsUnit S) (t : IsUnit T)
    (h : ∀ n : ℕ, 1 ≤ n →
      (q : ℂ)^n * (LinearMap.trace ℂ V (S^n) - LinearMap.trace ℂ W (T^n)) =
      a n * LinearMap.trace ℂ V (S^n) + b n) :
    ∀ z ∈ T.charpoly.roots, q * ‖z‖ ^ 2 ≤ R^2 := by
  obtain ⟨P,hP⟩ := Multiset.exists_cons_of_mem pole
  have sz := zero_not_root unit
  have zp : 0 ∉ P := fun m => Z.no_zero_pole (hP.symm ▸ Multiset.mem_cons_of_mem m)
  have qp := Q.no_zero_pole
  have tz : 0 ∉ T.charpoly.roots.map ((q : ℂ) * ·) := by
    intro m
    obtain ⟨x,hx,e⟩ := Multiset.mem_map.mp m
    exact zero_not_root t ((mul_eq_zero.mp e).resolve_left (Complex.ofReal_ne_zero.mpr pos.ne') ▸ hx)
  have eq : T.charpoly.roots.map ((q : ℂ) * ·) + times P S.charpoly.roots + Q.poles =
      times Z.zeros S.charpoly.roots + Q.zeros := by
    apply multiset_of_powers
    · simp [tz,nz zp sz,qp]
    · simp [nz Z.no_zero sz,Q.no_zero]
    intro n hn
    have e := h n hn
    rw [Z.formula _ hn,Q.formula _ hn,hP,Multiset.map_cons,Multiset.sum_cons,
      power_trace_roots,power_trace_roots] at e
    simp only [Multiset.map_add,Multiset.sum_add,product,Multiset.map_map,Function.comp_def,
      mul_pow,Multiset.sum_map_mul_left]
    linear_combination -e
  intro z hz
  have m : (q : ℂ)*z ∈ times Z.zeros S.charpoly.roots + Q.zeros := by
    rw [← eq]
    exact Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr
      (.inl (Multiset.mem_map.mpr ⟨z,hz,rfl⟩))))
  have k : ‖(q : ℂ)*z‖ ^ 2 ≤ q * R^2 := by
    rcases Multiset.mem_add.mp m with hm | hm
    · obtain ⟨x,hx,r⟩ := Multiset.mem_bind.mp hm
      obtain ⟨y,hy,e⟩ := Multiset.mem_map.mp r
      rw [← e,norm_mul,mul_pow]
      exact mul_le_mul (Z.small x hx) (pow_le_pow_left₀ (norm_nonneg _) (s y hy) _)
        (sq_nonneg _) pos.le
    exact Q.small _ hm
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg pos.le,mul_pow,sq,mul_assoc] at k
  exact (mul_le_mul_iff_right₀ pos).mp k

end CurveExpansion
end CatLib.Frobenius.External.Companion

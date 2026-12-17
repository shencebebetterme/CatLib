/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 21:41:13 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SpectralUpdate
public import CatLib.FusionCategory.Frobenius.PositiveCharacter

/-! # Trace integrality for two generators with a scalar plus rank-one twist

For quasi-unipotent X, write Y = a I + uφ with a a root of unity. If XY has
integral eigenvalues, apply the perturbation lemma to aX and XY.
Expanding a word at each occurrence of Y then reduces all traces to
the resulting matrix coefficients and traces of powers of X.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open Module External Constituent
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]

namespace RankOneUpdate

def ScalarPlusRankOne (Y : End ℂ V) : Prop :=
  ∃ (a : ℂ) (m : ℕ) (u : V) (φ : Dual ℂ V), 0 < m ∧ a^m = 1 ∧ Y = a • 1 + φ.smulRight u

variable [FiniteDimensional ℂ V]
local notation "tr" => LinearMap.trace ℂ V

private theorem positive_moment {X : End ℂ V} {a : ℂ} {m : ℕ}
    (base : ∀ z, X.HasEigenvalue z → IsIntegral ℤ z)
    (hm : 0 < m) (pa : a^m = 1) (u : V) (φ : Dual ℂ V)
    (spec : ∀ z, End.HasEigenvalue (X * (a • 1 + φ.smulRight u)) z → IsIntegral ℤ z)
    (k : ℕ) : IsIntegral ℤ (φ ((X^(k+1)) u)) := by
  have nz : a ≠ 0 := fun z => zero_ne_one ((zero_pow hm.ne').symm.trans (z ▸ pa))
  have ia : IsIntegral ℤ a := IsIntegral.of_pow hm (by rw [pa]; exact isIntegral_one)
  have scaled (z : ℂ) (h : End.HasEigenvalue (a • X) z) : IsIntegral ℤ z := by
    suffices IsIntegral ℤ (a⁻¹*z) by simpa [← mul_assoc,nz] using ia.mul this
    obtain ⟨v,hv,ne⟩ := h.exists_hasEigenvector
    apply base
    apply End.hasEigenvalue_of_hasEigenvector (x := v)
    refine ⟨End.mem_eigenspace_iff.mpr ?_,ne⟩
    rw [mul_smul,← End.mem_eigenspace_iff.mp hv,LinearMap.smul_apply,inv_smul_smul₀ nz]
  have e : X * (a • 1 + φ.smulRight u) = a • X + φ.smulRight (X u) := by
    rw [mul_add,mul_smul_comm,mul_one]
    congr 1
    ext v
    rw [End.mul_apply,LinearMap.smulRight_apply,LinearMap.smulRight_apply,map_smul]
  rw [e] at spec
  have h := integral_update (a • X) (X u) φ scaled spec k
  rw [smul_pow,LinearMap.smul_apply,← End.mul_apply,← pow_succ,map_smul] at h
  have inv : IsIntegral ℤ a⁻¹ := IsIntegral.of_pow hm (by rw [inv_pow,pa,inv_one]; exact isIntegral_one)
  have t := (inv.pow k).mul h
  rwa [smul_eq_mul,inv_pow,inv_mul_cancel_left₀ (pow_ne_zero k nz)] at t

private theorem trace_pair_of (ρ : Representation ℂ G V) {x y : G}
    (px : QuasiUnipotent ρ x) (zero : Periodic ρ x ∨ QuasiUnipotent ρ y)
    (ry : ScalarPlusRankOne (ρ y)) (prod : QuasiUnipotent ρ (x*y))
    (l : List G) (hl : ∀ g ∈ l, g = x ∨ g = y) :
    IsIntegral ℤ (tr (ρ l.prod)) := by
  obtain ⟨a,m,u,φ,hm,pa,hy⟩ := ry
  let X := ρ x
  have spec (z) : End.HasEigenvalue (ρ (x*y)) z → IsIntegral ℤ z := prod.integral
  rw [map_mul,hy] at spec
  have ha : IsIntegral ℤ a := IsIntegral.of_pow hm (by rw [pa]; exact isIntegral_one)
  have pos := positive_moment (X := X) (fun _ => px.integral) hm pa u φ spec
  have coeff (i : ℕ) : IsIntegral ℤ (φ ((X^i) u)) := by
    cases i with
    | succ k => exact pos k
    | zero =>
      rw [pow_zero,End.one_apply]
      rcases zero with ⟨n,hn,hx⟩|qy
      · have h := pos (n-1)
        rw [Nat.sub_add_cancel hn,show X^n = 1 by rw [map_pow] at hx; exact hx,End.one_apply] at h
        exact h
      have t := qy.trace
      rw [hy,map_add,map_smul,smul_eq_mul,LinearMap.trace_one,LinearMap.trace_smulRight] at t
      simpa using t.sub (ha.mul (isIntegral_natCast (finrank ℂ V)))
  let Good (L : End ℂ V) : Prop := (∀ i : ℕ, IsIntegral ℤ (tr (X^i * L))) ∧
    ∀ i j : ℕ, IsIntegral ℤ (φ ((X^i) (L ((X^j) u))))
  suffices Good (ρ l.prod) by simpa only [pow_zero,one_mul] using this.1 0
  induction l with
  | nil =>
    rw [List.prod_nil,map_one]
    constructor
    · intro i
      rw [mul_one]
      exact trace_pow_isIntegral_of_integral_eigenvalues X (fun _ => px.integral) i
    intro i j
    rw [End.one_apply,← End.mul_apply,← pow_add]
    exact coeff _
  | cons g l ih =>
    have h := ih fun t ht => hl t (List.mem_cons_of_mem _ ht)
    rw [List.prod_cons,map_mul]
    rcases hl g (List.mem_cons_self) with rfl|rfl
    · constructor
      · intro i
        rw [← mul_assoc,show ρ g = X from rfl,← pow_succ]
        exact h.1 _
      · intro i j
        rw [End.mul_apply,← End.mul_apply,show ρ g = X from rfl,← pow_succ]
        exact h.2 _ _
    let L := ρ l.prod
    rw [hy]
    constructor
    · intro i
      have eq : X^i * ((a • 1 + φ.smulRight u) * L) =
          a • (X^i * L) + (φ.comp L).smulRight ((X^i) u) := by
        ext v
        simp only [End.mul_apply,LinearMap.add_apply,LinearMap.smul_apply,End.one_apply,
          LinearMap.smulRight_apply,map_add,map_smul,LinearMap.comp_apply]
      rw [eq,map_add,map_smul,smul_eq_mul,LinearMap.trace_smulRight]
      exact (ha.mul (h.1 i)).add (by simpa only [pow_zero,End.one_apply,LinearMap.comp_apply,L] using h.2 0 i)
    · intro i j
      simp only [End.mul_apply,LinearMap.add_apply,LinearMap.smul_apply,End.one_apply,
        LinearMap.smulRight_apply,map_add,map_smul,smul_eq_mul]
      exact (ha.mul (h.2 i j)).add (IsIntegral.mul
        (by simpa only [pow_zero,End.one_apply] using h.2 0 j) (coeff i))

theorem trace_pair_quasi (ρ : Representation ℂ G V) {x y : G}
    (px : QuasiUnipotent ρ x) (py : QuasiUnipotent ρ y)
    (ry : ScalarPlusRankOne (ρ y)) (prod : QuasiUnipotent ρ (x*y))
    (l : List G) (hl : ∀ g ∈ l, g = x ∨ g = y) :
    IsIntegral ℤ (tr (ρ l.prod)) :=
  trace_pair_of ρ px (.inr py) ry prod l hl

theorem trace_pair (ρ : Representation ℂ G V) {x y : G}
    (px : Periodic ρ x) (ry : ScalarPlusRankOne (ρ y)) (prod : QuasiUnipotent ρ (x*y))
    (l : List G) (hl : ∀ g ∈ l, g = x ∨ g = y) :
    IsIntegral ℤ (tr (ρ l.prod)) :=
  trace_pair_of ρ px.quasiUnipotent (.inl px) ry prod l hl

end RankOneUpdate
end CatLib.Frobenius

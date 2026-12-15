module

public import CatLib.FusionCategory.Frobenius.PerturbationMoments
public import CatLib.FusionCategory.Frobenius.PositiveCharacter

/-! # Trace integrality for two generators with a scalar plus rank-one twist

For periodic X, write Y = a I + uφ with a a root of unity. If XY has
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

private theorem moment {X : End ℂ V} {a : ℂ} {m n : ℕ} (hn : 0 < n) (px : X^n = 1)
    (hm : 0 < m) (pa : a^m = 1) (u : V) (φ : Dual ℂ V)
    (spec : ∀ z, End.HasEigenvalue (X * (a • 1 + φ.smulRight u)) z → IsIntegral ℤ z)
    (i : ℕ) : IsIntegral ℤ (φ ((X^i) u)) := by
  have per : (a • X)^(n*m) = 1 := by
    rw [smul_pow,pow_mul X,px,one_pow,mul_comm n,pow_mul,pa,one_pow,one_smul]
  have e : X * (a • 1 + φ.smulRight u) = a • X + φ.smulRight (X u) := by
    rw [mul_add,mul_smul_comm,mul_one]
    congr 1
    ext v
    rw [End.mul_apply,LinearMap.smulRight_apply,LinearMap.smulRight_apply,map_smul]
  rw [e] at spec
  let k := i+n-1
  have h := integral (a • X) (X u) φ (Nat.mul_pos hn hm) per spec k
  rw [smul_pow,LinearMap.smul_apply,← End.mul_apply,← pow_succ,show k+1 = i+n by unfold k; omega,
    pow_add,px,mul_one,map_smul] at h
  have inv : IsIntegral ℤ a⁻¹ := IsIntegral.of_pow hm (by rw [inv_pow,pa,inv_one]; exact isIntegral_one)
  have nz : a ≠ 0 := fun z => zero_ne_one ((zero_pow hm.ne').symm.trans (z ▸ pa))
  have t := (inv.pow k).mul h
  rwa [smul_eq_mul,inv_pow,inv_mul_cancel_left₀ (pow_ne_zero k nz)] at t

variable [FiniteDimensional ℂ V]
local notation "tr" => LinearMap.trace ℂ V

theorem trace_pair (ρ : Representation ℂ G V) {x y : G}
    (px : Periodic ρ x) (ry : ScalarPlusRankOne (ρ y)) (prod : QuasiUnipotent ρ (x*y))
    (l : List G) (hl : ∀ g ∈ l, g = x ∨ g = y) :
    IsIntegral ℤ (tr (ρ l.prod)) := by
  obtain ⟨a,m,u,φ,hm,pa,hy⟩ := ry
  obtain ⟨n,hn,hx⟩ := px
  rw [map_pow] at hx
  let X := ρ x
  have spec (z) : End.HasEigenvalue (ρ (x*y)) z → IsIntegral ℤ z := prod.integral
  rw [map_mul,hy] at spec
  have coeff := moment hn hx hm pa u φ spec
  have ha : IsIntegral ℤ a := IsIntegral.of_pow hm (by rw [pa]; exact isIntegral_one)
  let Good (L : End ℂ V) : Prop := (∀ i : ℕ, IsIntegral ℤ (tr (X^i * L))) ∧
    ∀ i j : ℕ, IsIntegral ℤ (φ ((X^i) (L ((X^j) u))))
  suffices Good (ρ l.prod) by simpa only [pow_zero,one_mul] using this.1 0
  induction l with
  | nil =>
    rw [List.prod_nil,map_one]
    constructor
    · intro i
      rw [mul_one]
      exact RankTwo.trace_integral ⟨n,hn,by rw [← pow_mul,mul_comm,pow_mul,show X^n = 1 from hx,one_pow]⟩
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

end RankOneUpdate
end CatLib.Frobenius

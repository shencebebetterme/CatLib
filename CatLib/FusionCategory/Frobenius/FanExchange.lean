/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 04:14:33 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TriangleTrace
public import CatLib.FusionCategory.Frobenius.QuasiTwists

/-! # Reversing three successive letters in a longer cycle

The two extra diagonals of the pentagon can be moved to the ends.
If both commute with the two neighboring rank-one maps, they act
there by algebraic units. Thus both orientations are integral modulo
the same valuation rings. Their product after scalar subtraction
factors into four strictly shorter traces.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius

theorem Pentagon.Diagram.exchange {G : Type} [Group G] (p : Diagram G) :
    p.a⁻¹*(p.d*p.c*p.b)*p.e⁻¹ = p.e⁻¹*(p.b*p.c*p.d)*p.a⁻¹ := by
  have e := p.reorder
  rw [mul_assoc _ _ p.b,mul_assoc p.c,p.eb.inv_left.eq] at e
  conv_rhs at e =>
    rw [p.ce.inv_right.eq,← mul_assoc p.b,p.eb.symm.inv_right.eq,
      p.da.symm.inv_left.eq]
  simpa only [mul_assoc] using e

namespace RankOneUpdate.Fan
open Module External
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
local notation "M" => End ℂ V
local notation "tr" => LinearMap.trace ℂ V

theorem coupled {x y a b : ℂ} (prod : IsIntegral ℤ (x*y)) (l : IsIntegral ℤ (a-x))
    (r : IsIntegral ℤ (b-y)) (same : ∀ R : ValuationSubring ℂ,
      (integralClosure ℤ ℂ).toSubring ≤ R.toSubring → (a ∈ R ↔ b ∈ R)) :
    IsIntegral ℤ x ∧ IsIntegral ℤ y := by
  have both (R : ValuationSubring ℂ) (le : (integralClosure ℤ ℂ).toSubring ≤ R.toSubring) :
      x ∈ R ∧ y ∈ R := by
    have eq : x ∈ R ↔ y ∈ R := by
      have aux (p q : ℂ) (e : IsIntegral ℤ (p-q)) : p ∈ R ↔ q ∈ R :=
        ⟨fun h => by simpa using R.sub_mem h (le e),
         fun h => by simpa using R.toSubring.add_mem (le e) h⟩
      exact (aux a x l).symm.trans ((same R le).trans (aux b y r))
    rcases R.mem_or_inv_mem x with h|h
    · exact ⟨h,eq.mp h⟩
    by_cases z : x = 0
    · have hz : x ∈ R := z.symm ▸ R.zero_mem
      exact ⟨hz,eq.mp hz⟩
    have hy : y ∈ R.toSubring := by simpa only [inv_mul_cancel_left₀ z] using R.toSubring.mul_mem h (le prod)
    exact ⟨eq.mpr hy,hy⟩
  constructor
  · by_contra bad
    obtain ⟨R,le,ne⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn
      (show x ∉ (integralClosure ℤ ℂ).toSubring from bad)
    exact ne (both R le).1
  by_contra bad
  obtain ⟨R,le,ne⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn
    (show y ∉ (integralClosure ℤ ℂ).toSubring from bad)
  exact ne (both R le).2

theorem scale {ρ : Representation ℂ G V} {g : G} (q : QuasiUnipotent ρ g)
    {A : M} (rank : RankOneOrZero A) (comm : Commute A (ρ g)) :
    ∃ c : ℂ, IsIntegral ℤ c ∧ A * ρ g = c • A := by
  by_cases zero : A = 0
  · exact ⟨1,isIntegral_one,by simp [zero]⟩
  obtain ⟨c,_,e⟩ := commute_scale rank (x := ρ.toHomUnits g) comm
  refine ⟨c,q.integral ?_,e⟩
  obtain ⟨v,h⟩ := DFunLike.ne_iff.mp zero
  apply End.hasEigenvalue_of_hasEigenvector (x := A v)
  refine ⟨End.mem_eigenspace_iff.mpr ?_,h⟩
  exact LinearMap.congr_fun (comm.symm.eq.trans e) v

variable [FiniteDimensional ℂ V]

theorem reverse_prod {P D C B : M} (p : RankOneOrZero P) (d : RankOneOrZero D)
    (c : RankOneOrZero C) (b : RankOneOrZero B) :
    tr (P*(D*C*B)) * tr (P*(B*C*D)) = tr (P*D) * tr (P*B) * tr (D*C) * tr (B*C) := by
  obtain ⟨u,f,rfl⟩ := p
  obtain ⟨v,g,rfl⟩ := d
  obtain ⟨w,h,rfl⟩ := c
  obtain ⟨z,k,rfl⟩ := b
  simp only [mul_assoc,product_form,LinearMap.trace_smulRight,LinearMap.comp_apply,
    LinearMap.smulRight_apply,map_smul,smul_eq_mul]
  ring

def Ends (ρ : Representation ℂ G V) (P : M) (g : G) : Prop :=
  (∃ u : ℂ, IsIntegral ℤ u ∧ P * ρ g = u • P) ∧
  (∃ v : ℂ, IsIntegral ℤ v ∧ ρ g * P = v • P)

variable {ρ : Representation ℂ G V} {P : End ℂ V} {g h : G}

omit [FiniteDimensional ℂ V] in
theorem ends_of_neighbors (q : QuasiUnipotent ρ g) {L R S T : M}
    (a : P = S*L) (b : P = R*T) (l : RankOneOrZero L) (r : RankOneOrZero R)
    (lc : Commute L (ρ g)) (rc : Commute R (ρ g)) : Ends ρ P g := by
  obtain ⟨u,iu,eu⟩ := scale q l lc
  obtain ⟨v,iv,ev⟩ := scale q r rc
  exact ⟨⟨u,iu,by rw [a,mul_assoc,eu,mul_smul_comm]⟩,
    ⟨v,iv,by rw [b,← mul_assoc,rc.symm.eq,ev,smul_mul_assoc]⟩⟩

omit [FiniteDimensional ℂ V] in
theorem sandwich (R : ValuationSubring ℂ)
    (le : (integralClosure ℤ ℂ).toSubring ≤ R.toSubring)
    (a : Ends ρ P g) (b : Ends ρ P h) {X : M} (m : tr (P*X) ∈ R) :
    tr (P*(ρ g * X * ρ h)) ∈ R := by
  obtain ⟨u,iu,eu⟩ := a.1
  obtain ⟨v,iv,ev⟩ := b.2
  rw [← mul_assoc,LinearMap.trace_mul_comm,← mul_assoc,ev,smul_mul_assoc,← mul_assoc,
    eu,smul_mul_assoc,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  exact R.toSubring.mul_mem (le iv) (R.toSubring.mul_mem (le iu) m)

omit [FiniteDimensional ℂ V] in
theorem same (a : Ends ρ P g) (b : Ends ρ P h)
    (ai : Ends ρ P g⁻¹) (bi : Ends ρ P h⁻¹) {X Y : M}
    (eq : ρ g⁻¹ * X * ρ h⁻¹ = ρ h⁻¹ * Y * ρ g⁻¹)
    (R : ValuationSubring ℂ) (le : (integralClosure ℤ ℂ).toSubring ≤ R.toSubring) :
    tr (P*X) ∈ R ↔ tr (P*Y) ∈ R := by
  have cancel (u v : G) (Z : M) :
      ρ u * (ρ u⁻¹ * Z * ρ v⁻¹) * ρ v = Z := by
    rw [← mul_assoc,← mul_assoc,← map_mul,mul_inv_cancel,map_one,one_mul,
      mul_assoc,← map_mul,inv_mul_cancel,map_one,mul_one]
  constructor
  · intro m
    have z := sandwich R le ai bi m
    rw [eq] at z
    simpa only [cancel] using sandwich R le b a z
  intro m
  have z := sandwich R le bi ai m
  rw [← eq] at z
  simpa only [cancel] using sandwich R le a b z

end RankOneUpdate.Fan
end CatLib.Frobenius

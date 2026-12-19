/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 12:33:37 +08:00
-/
module

public import CatLib.Modular.Transitive.EvenRows

/-! # Transitivity of the even quantum rows at levels congruent to two modulo four -/

@[expose] public section
noncomputable section
namespace CatLib.Transitive
open CategoryTheory MonoidalCategory FusionCenter SlTwo
open scoped Classical
set_option maxHeartbeats 900000
variable {k : ℕ} {q : ℂ}
local notation "Iₖ" => Fin (k / 2 + 1)
set_option backward.isDefEq.respectTransparency false
namespace EvenRows

/-- Transitivity of the normalized even rows at the specified quantum parameter. -/
def Orbit (k : ℕ) (q : ℂ) : Prop :=
  ∀ i : Fin (k/2+1), ∃ σ : ℂ ≃ₐ[ℚ] ℂ, ∀ j : Fin (k/2+1),
    σ (bracket q (2*j.val+1)) = bracket (q^(2*i.val+1)) (2*j.val+1)

theorem coprime (prim : IsPrimitiveRoot (q^2) (k+2)) (large : 2 ≤ k) :
    Orbit k q ↔ ∀ i : Iₖ, (2*i.val+1).Coprime (k+2) := by
  constructor
  · intro h i
    obtain ⟨σ,a⟩ := h i
    exact test prim (by omega) (by omega) σ (a ⟨1,by omega⟩)
  intro h i
  have odd : Odd (2*i.val+1) := ⟨_,rfl⟩
  obtain ⟨σ,act⟩ := CyclotomicProjection.power_automorphism
    (show 0 < 2*(k+2) by omega) (odd.coprime_two_left.mul_left (h i).symm)
  have e := act q (by rw [pow_mul,prim.pow_eq_one])
  refine ⟨σ,fun j => ?_⟩
  simp only [bracket,map_div₀,map_sub,map_inv₀,map_pow,e]

theorem criterion {m : ℕ} (level : k = 4*m+2) (prim : IsPrimitiveRoot (q^2) (k+2)) :
    Orbit k q ↔ ∃ x : ℕ, m+1 = 2^x := by
  rw [coprime prim (by omega)]
  have size : k+2 = 4*(m+1) := by omega
  constructor
  · intro h
    refine ⟨_,Nat.eq_prime_pow_of_unique_prime_dvd (by omega) ?_⟩
    intro p pr dvd
    rcases pr.eq_two_or_odd with a|odd
    · exact a
    obtain ⟨j,e⟩ := Nat.odd_iff.mpr odd
    have := Nat.le_of_dvd (by omega : 0 < m+1) dvd
    have cop := h ⟨j,by omega⟩
    change (2*j+1).Coprime (k+2) at cop
    rw [← e,size] at cop
    exact (pr.ne_one (cop.eq_one_of_dvd (dvd_mul_of_dvd_right dvd 4))).elim
  rintro ⟨x,hx⟩ i
  rw [size,hx,show 4 = 2^2 by decide,← pow_add]
  exact (show Odd (2*i.val+1) from ⟨_,rfl⟩).coprime_two_right.pow_right _

end EvenRows
end CatLib.Transitive

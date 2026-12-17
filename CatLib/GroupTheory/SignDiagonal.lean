/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 04:00:23 +08:00
-/
module

public import CatLib.GroupTheory.AlternatingH2

/-! # Simultaneous bicharacter lifts of sign characters -/

@[expose] public section
noncomputable section
namespace CatLib
open AbelianThreeCocycle
open scoped Classical
universe u
variable (G A : Type u) [CommGroup G] [CommGroup A]

/-- Choose a bicharacter linearly in a character, with the
prescribed diagonal for all characters of order dividing two. -/
theorem exists_sign_lift [Finite G] :
    ∃ d : (G →* A) →* (G →* G →* A),
      ∀ χ : G →* A, (∀ x, χ x * χ x = 1) → ∀ x, d χ x x = χ x := by
  let P (f : G →* G) := ∃ d : (G →* A) →* (G →* G →* A),
    ∀ χ : G →* A, (∀ x, χ x * χ x = 1) → ∀ x, d χ x x = χ (f x)
  have base : P 1 := ⟨1,by simp⟩
  have join (f g : G →* G) (h : P f) (l : P g) : P (f*g) := by
    obtain ⟨d,r⟩ := h
    obtain ⟨e,t⟩ := l
    exact ⟨d*e,fun χ hχ x => by simp [r χ hχ,t χ hχ]⟩
  have axis (V : Type) [CommGroup V] [Finite V] [IsCyclic V] (i : V →* G) (p : G →* V) :
      P (i.comp p) := by
    obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := V)
    choose r hr using fun x => Subgroup.mem_zpowers_iff.mp (hg (p x))
    let b (χ : G →* A) (x y : G) := χ (i (p x)) ^ r y
    have mul (χ : G →* A) (x y z : G) : b χ (x*y) z = b χ x z * b χ y z := by
      simp [b,mul_zpow]
    have sym (χ : G →* A) (x y : G) : b χ x y = b χ y x := by
      simp only [b,← hr x,← hr y,map_zpow,← zpow_mul,mul_comm (r x) (r y)]
    let d (χ : G →* A) := MonoidHom.mk' (fun x => MonoidHom.mk' (b χ x) fun y z => by
      rw [sym,mul,sym χ y,sym χ z]) (fun x y => MonoidHom.ext (mul χ x y))
    refine ⟨MonoidHom.mk' d (fun χ ψ => MonoidHom.ext fun x => MonoidHom.ext fun y =>
      mul_zpow (χ (i (p x))) (ψ (i (p x))) (r y)),fun χ hχ x => ?_⟩
    change χ (i (p x)) ^ r x = χ (i (p x))
    rw [← hr x,map_zpow,map_zpow,← zpow_mul]
    have e : χ (i g) ^ (2 : ℤ) = 1 := by simpa [pow_two] using hχ (i g)
    obtain ⟨n,hn⟩ : (2 : ℤ) ∣ r x * r x - r x := by
      rw [← sub_one_mul]
      rcases Int.even_or_odd (r x) with h | h
      · exact dvd_mul_of_dvd_right (even_iff_two_dvd.mp h) _
      · exact dvd_mul_of_dvd_left (even_iff_two_dvd.mp (by obtain ⟨j,hj⟩ := h; exact ⟨j,by omega⟩)) _
    rw [show r x * r x = 2*n + r x by omega,zpow_add,zpow_mul,e,one_zpow,one_mul]
  exact cyclicFactors P base join axis

variable {G A}

/-- A sign character trivial on u can be lifted with u in the radical. -/
theorem sign_lift_at [Finite G] (u : G) :
    ∃ d : ((G ⧸ Subgroup.zpowers u) →* A) →* (G →* G →* A),
      ∀ χ, (∀ x, χ x * χ x = 1) → ∀ x, d χ x x = χ (QuotientGroup.mk x) ∧ d χ x u = 1 := by
  let p := QuotientGroup.mk' (Subgroup.zpowers u)
  obtain ⟨e,h⟩ := exists_sign_lift (G ⧸ Subgroup.zpowers u) A
  let d (χ : (G ⧸ Subgroup.zpowers u) →* A) := MonoidHom.mk' (fun x => (e χ (p x)).comp p)
    (fun x y => MonoidHom.ext fun z => by simp)
  refine ⟨MonoidHom.mk' d (fun χ ψ => MonoidHom.ext fun x => MonoidHom.ext fun y => ?_),?_⟩
  · change e (χ*ψ) (p x) (p y) = e χ (p x) (p y) * e ψ (p x) (p y)
    simp
  · intro χ hx x
    refine ⟨h χ hx _,?_⟩
    change e χ (p x) (p u) = 1
    have z : p u = 1 := by
      rw [QuotientGroup.mk'_apply,QuotientGroup.eq_one_iff]
      exact Subgroup.mem_zpowers _
    rw [z,map_one]

end CatLib

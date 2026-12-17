/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 04:02:18 +08:00
-/
module

public import CatLib.GroupTheory.CharacteristicPairing
public import CatLib.GroupTheory.PreMetricFermion

/-! # The extra sign in the group of characteristic pairings -/

@[expose] public section
noncomputable section
namespace CatLib.CharacteristicPairing
open Additive Multiplicative
open scoped Classical
universe u
variable {G k : Type u} [CommGroup G] [Field k] {u : G}

theorem trivial_of_square (hu : u * u = 1) (sq : ∃ x, x ^ 2 = u)
    (b : characteristicPairs u kˣ) : value u kˣ b = 1 := by
  obtain ⟨x,e⟩ := sq
  change b.val u u = 1
  refine (congrArg (fun y => b.val y u) e.symm).trans ?_
  rw [pow_two,map_mul,MonoidHom.mul_apply,← map_mul,hu,map_one]

theorem parity (ns : ¬ ∃ x, x ^ 2 = u) :
    ∃ d : Additive G →+ ZMod 2, d (ofMul u) = 1 := by
  apply exists_parity_character
  rintro ⟨x,h⟩
  exact ns ⟨x.toMul,congrArg Additive.toMul h⟩

/-- For an element of order two this is precisely the direct factor condition. -/
theorem split_iff :
    (∃ d : Additive G →+ ZMod 2, d (ofMul u) = 1) ↔ ¬ ∃ x, x ^ 2 = u := by
  refine ⟨?_,parity⟩
  rintro ⟨d,hd⟩ ⟨x,e⟩
  have r : ∀ i : ZMod 2, i + i = 0 := by decide
  rw [← e,pow_two,ofMul_mul,map_add,r] at hd
  exact zero_ne_one hd

theorem exists_extra (k : Type u) [Field k] (ns : ¬ ∃ x, x ^ 2 = u) :
    ∃ b : characteristicPairs u kˣ, b * b = 1 ∧ value u kˣ b = -1 := by
  obtain ⟨d,hd⟩ := parity ns
  have cases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have two : (1 : ZMod 2) + 1 = 0 := by decide
  let χ : G →* kˣ := MonoidHom.mk' (fun x => if d (ofMul x) = 0 then 1 else -1) (by
    intro x y
    rw [ofMul_mul,map_add]
    rcases cases (d (ofMul x)) with h|h <;> rcases cases (d (ofMul y)) with e|e <;>
      simp [h,e,two])
  have tt : χ * χ = 1 := MonoidHom.ext fun x => by
    change (if d (ofMul x) = 0 then (1 : kˣ) else -1) * _ = _
    rcases cases (d (ofMul x)) with h|h <;> simp [χ,h]
  let b : G →* G →* kˣ := MonoidHom.mk' (fun x => if d (ofMul x) = 0 then 1 else χ) (by
    intro x y
    rw [ofMul_mul,map_add]
    rcases cases (d (ofMul x)) with h|h <;> rcases cases (d (ofMul y)) with e|e <;>
      simp [h,e,two,tt])
  have diag (x : G) : b x x = b x u := by
    rcases cases (d (ofMul x)) with h|h <;> simp [b,χ,h,hd]
  refine ⟨⟨b,diag⟩,Subtype.ext (MonoidHom.ext fun x => ?_),?_⟩
  · change b x * b x = 1
    change (if d (ofMul x) = 0 then (1 : G →* kˣ) else χ) *
      (if d (ofMul x) = 0 then (1 : G →* kˣ) else χ) = 1
    split
    · exact one_mul (1 : G →* kˣ)
    · exact tt
  · change b u u = -1
    simp [b,χ,hd]

abbrev Two := Multiplicative (ZMod 2)

theorem extraEquiv (hu : u * u = 1) (ns : ¬ ∃ x, x ^ 2 = u) (k : Type u) [Field k] [CharZero k] :
    Nonempty (((value u kˣ).ker × Two) ≃* characteristicPairs u kˣ) := by
  obtain ⟨b,bb,e⟩ := exists_extra k ns
  let t : Two := ofAdd 1
  have cases : ∀ x : Two, x = 1 ∨ x = t := by unfold t; decide
  have two : t*t = 1 := by unfold t; decide
  let s : Two →* characteristicPairs u kˣ := MonoidHom.mk' (fun i => if i = 1 then 1 else b) (by
    intro x y
    rcases cases x with rfl|rfl <;> rcases cases y with rfl|rfl <;>
      simp [two,bb,show t ≠ 1 by unfold t; decide])
  have st : s t = b := by simp [s,show t ≠ 1 by unfold t; decide]
  let F := ((value u kˣ).ker.subtype.comp (MonoidHom.fst _ Two)) *
    (s.comp (MonoidHom.snd _ _))
  refine ⟨MulEquiv.ofBijective F ⟨(injective_iff_map_eq_one _).mpr ?_,?_⟩⟩
  · rintro ⟨x,i⟩ h
    change x.val * s i = 1 at h
    rcases cases i with rfl|rfl
    · rw [map_one,mul_one] at h
      exact Prod.ext (Subtype.ext h) rfl
    · have w := congrArg (value u kˣ) h
      rw [st,map_mul,MonoidHom.mem_ker.mp x.property,e,one_mul,map_one] at w
      exact absurd (congrArg Units.val w : (-1 : k) = 1) (by norm_num)
  · intro y
    have z : value u kˣ y * value u kˣ y = 1 := by
      change y.val u u * y.val u u = 1
      rw [← map_mul,hu,map_one]
    have sq : (value u kˣ y : k)^2 = 1 := by rw [pow_two]; exact congrArg Units.val z
    rcases sq_eq_one_iff.mp sq with h|h
    · exact ⟨(⟨y,Units.ext h⟩,1),show y * s 1 = y by rw [map_one,mul_one]⟩
    · have hy : value u kˣ y = -1 := Units.ext h
      have w : y*b ∈ (value u kˣ).ker := by rw [MonoidHom.mem_ker,map_mul,e,hy]; simp
      exact ⟨(⟨y*b,w⟩,t),show y*b*s t = y by rw [st,mul_assoc,bb,mul_one]⟩

end CatLib.CharacteristicPairing

/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 10:57:57 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CommonOpen

/-! # Simultaneous projective ratios of a finite family -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Arrangement

/-- Index the projective factors by every nonempty set of forms. -/
abbrev Block (E : Type) := {s : Set E // s.Nonempty}

/-- A standard open chooses a denominator in each factor. -/
abbrev Choice (E : Type) := (s : Block E) → s.val

variable {E R B : Type} [Fintype E] [CommRing R] [CommRing B] (a : E → Rˣ)
    (e : B →+* R)

def anyChoice (E : Type) : Choice E := fun s => ⟨s.2.choose,s.2.choose_spec⟩

def weight (i : Choice E) : Rˣ := (∏ s, a (i s).val)⁻¹

theorem fraction (i j : Choice E) :
    (weight a i)⁻¹ * weight a j = ∏ s, a (i s).val / a (j s).val := by
  rw [Finset.prod_div_distrib,weight,weight,inv_inv,div_eq_mul_inv]

theorem replace (i : Choice E) (s : Block E) (b : s.val) :
    (weight a i)⁻¹ * weight a (update i s b) = a (i s).val / a b.val := by
  rw [fraction,Finset.prod_eq_single_of_mem s (Finset.mem_univ _),update_self]
  intro t _ ht
  rw [update_of_ne ht,div_self']

def regular (a : E → Rˣ) (i : Choice E) (S : Subring R) : Prop :=
  ∀ (s : Block E) (b : E), b ∈ s.val → (a (i s).val / a b).val ∈ S

theorem chart (i : Choice E) : regular a i (baseRing e (weight a) i) := by
  intro s b hb
  rw [← show (weight a i)⁻¹ * weight a (update i s ⟨b,hb⟩) = a (i s).val / a b from
    replace a i s ⟨b,hb⟩]
  exact base_ratio _ _ _ _

theorem generates {i : Choice E} {S : Subring R}
    (sc : ∀ b, e b ∈ S) (h : regular a i S) : baseRing e (weight a) i ≤ S := by
  refine base_le sc fun j => ?_
  rw [← Units.val_mul,fraction,Units.coe_prod]
  exact S.prod_mem fun s _ => h s _ (j s).2

omit [Fintype E] in
theorem compare {i : Choice E} {S : Subring R} (h : regular a i S) (b c : E) :
    (a b / a c).val ∈ S ∨ (a c / a b).val ∈ S := by
  let s : Block E := ⟨{b,c},by simp⟩
  have he : (i s).val = b ∨ (i s).val = c := (i s).2
  rcases he with he|he
  · exact .inl (he ▸ h s c (by simp [s]))
  exact .inr (he ▸ h s b (by simp [s]))

theorem every (b c : E) : (a b / a c).val ∈ openBase e (weight a) := by
  let s : Block E := ⟨{b,c},by simp⟩
  let i := update (anyChoice E) s ⟨b,by simp [s]⟩
  have h := chart a e i s c (by simp [s])
  simp only [i,update_self] at h
  exact base_open _ _ _ h

end Arrangement

end CatLib.Frobenius.External.Companion.Specialization

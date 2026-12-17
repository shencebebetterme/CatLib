/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:16:16 +08:00
-/
module

public import CatLib.Modular.WZW.CharacterTriangular
public import CatLib.Modular.WZW.LevelBound

/-! # Recovering the formal character from its alcove values

The shifted dominant coefficients of the cleared character are precisely
its coordinates in the regular character basis. A simple with highest
level `r` only has coefficients at labels of level at most `r`.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW
open Module LieTheory.Affine AlternatingFourier
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {t : DynkinType} {k : ℕ}

theorem DynkinType.translatedSum_shifted (a b : Weight t k) :
    t.translatedSum 0 a.shifted b.shifted = if a = b then 1 else 0 := by
  have hu (w : t.WeylGroup) (e : t.onLattice w a.shifted = b.shifted) : a = b ∧ w = 1 := by
    apply t.orbit_unique k a b w 1
    rw [show w.val a.shifted = (1 : t.WeylGroup).val b.shifted from congrArg Subtype.val e,
      sub_self, smul_zero]
    exact Submodule.zero_mem _
  rw [DynkinType.translatedSum, Finsupp.finsetSum_apply,
    Finset.sum_eq_single_of_mem (1 : t.WeylGroup) (Finset.mem_univ _)]
  · change Finsupp.single (0 + t.onLattice 1 a.shifted) _ b.shifted = _
    simp only [zero_add, t.onLattice_one, map_one, Finsupp.single_apply, Weight.shifted_injective.eq_iff]
  · intro w _ hw
    exact Finsupp.single_eq_of_ne (fun e => hw (hu w (by rw [zero_add] at e; exact e.symm)).2)

namespace Weight
variable (a : Weight t k)
local notation "μ" => fun (i : a.alcoveModule.Index) =>
  t.dynkinCoordinates.symm (a.alcoveModule.p.degree i)
local notation "S" => ∑ i, t.translatedSum ((μ) i) (shifted (vacuum t k))
local notation "H" => fun (b : Weight t k) => t.height (degree b)

/-- The actual character expanded in the normalized basis of formal characters. -/
def characterCoefficient (b : Weight t k) : ℂ := (t.characterBasis k).repr a.actualCharacter b

theorem characterCoefficient_expansion :
    letI := a.alcoveFintype
    (S) = ∑ b, a.characterCoefficient b • t.translatedSum 0 b.shifted := by
  let := a.alcoveFintype
  obtain ⟨c,_,_,he⟩ := a.character_triangular
  have h : a.actualCharacter = ∑ b, c b • t.characterBasis k b := by
    funext z
    apply mul_right_cancel₀ (t.normalizedS_vacuum_ne_zero k z)
    simp only [actualCharacter, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      DynkinType.characterBasis_apply, DynkinType.character_alcove, Finset.sum_mul,
      mul_assoc, div_mul_cancel₀ _ (t.normalizedS_vacuum_ne_zero k z)]
    simp_rw [← t.eval_translatedSum k _ (vacuum t k) z]
    rw [← Finset.mul_sum, ← map_sum, he, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_smul, smul_eq_mul, mul_left_comm, t.eval_translatedSum, t.phase_zero, one_mul]
  rw [he]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp [-DynkinType.characterBasis_apply,characterCoefficient,h,Finsupp.finsetSum_apply,Finsupp.single_apply]

theorem characterCoefficient_eq (b : Weight t k) :
    letI := a.alcoveFintype
    a.characterCoefficient b = (S) b.shifted := by
  let := a.alcoveFintype
  rw [a.characterCoefficient_expansion, Finsupp.finsetSum_apply]
  simp [Finsupp.smul_apply, DynkinType.translatedSum_shifted]

theorem characterCoefficient_level (b : Weight t k) (h : t.level a.val < t.level b.val) :
    a.characterCoefficient b = 0 := by
  let := a.alcoveFintype
  rw [a.characterCoefficient_eq, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [shifted_vacuum, DynkinType.translatedSum, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun w _ => Finsupp.single_eq_of_ne ?_
  intro e
  change b.shifted = (μ) i + t.onLattice w t.weylVector at e
  have eq := congrArg (fun z => t.signedLevel (t.dynkinCoordinates z)) e
  dsimp only at eq
  rw [shifted_eq, vector, t.coordinates_add, t.coordinates_add, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply, map_add, map_add, t.signedLevel_cast] at eq
  have hi : t.signedLevel (a.alcoveModule.p.degree i) ≤ (t.level a.val : ℤ) :=
    a.integrable_level i
  have hw := (t.rho_bounds w).1
  omega

theorem characterCoefficient_height :
    a.characterCoefficient a = 1 ∧ ∀ b, b ≠ a → (H) a ≤ (H) b → a.characterCoefficient b = 0 := by
  obtain ⟨c,hc,hc',he⟩ := a.actualCharacter_triangular
  have e : a.characterCoefficient = c := by
    funext b
    simp [-DynkinType.characterBasis_apply,characterCoefficient,he,Finsupp.finsetSum_apply,Finsupp.single_apply]
  rw [e]
  exact ⟨hc,hc'⟩

/-- The non-leading terms have strictly smaller height and no higher level. -/
theorem actualCharacter_lower (d : Weight t k) :
    a.actualCharacter d = t.character k a.val d +
      ∑ b : Weight t k with t.height b.degree < t.height a.degree ∧ t.level b.val ≤ t.level a.val,
        a.characterCoefficient b * t.character k b.val d := by
  have e := congrFun ((t.characterBasis k).sum_repr a.actualCharacter) d
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, DynkinType.characterBasis_apply] at e
  rw [← e, ← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
  change a.characterCoefficient a * _ + ∑ b ∈ Finset.univ.erase a,
    a.characterCoefficient b * _ = _
  rw [a.characterCoefficient_height.1, one_mul]
  congr 1
  symm
  apply Finset.sum_subset
  · intro b hb
    exact Finset.mem_erase.mpr ⟨fun h => (Finset.mem_filter.mp hb).2.1.ne (congrArg (H) h),
      Finset.mem_univ b⟩
  · intro b hb h
    have hn := Finset.ne_of_mem_erase hb
    by_cases hh : (H) a ≤ (H) b
    · rw [a.characterCoefficient_height.2 b hn hh, zero_mul]
    · rw [a.characterCoefficient_level b (lt_of_not_ge fun e =>
        h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt_of_not_ge hh,e⟩)),zero_mul]

/-- Agreement on all shifted alcove points certifies the formal Weyl identity. -/
theorem hasAlcoveCharacter_of_actualCharacter
    (h : ∀ b, a.actualCharacter b = t.character k a.val b) : a.HasAlcoveCharacter := by
  let := a.alcoveFintype
  have he : a.actualCharacter = t.characterBasis k a := (funext h).trans (t.characterBasis_apply _ _).symm
  change (S) = _
  rw [a.characterCoefficient_expansion]
  simp [-DynkinType.characterBasis_apply,characterCoefficient,he,Finsupp.single_apply, ite_smul]

end Weight
end CatLib.WZW

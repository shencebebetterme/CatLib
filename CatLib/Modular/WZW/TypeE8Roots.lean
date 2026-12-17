/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 22:12:05 +08:00
-/
module

public import CatLib.Modular.WZW.TypeE8RootOrbit
public import CatLib.Modular.WZW.TypeE8Position

/-! # The 120 positive roots of E₈

The sign of a root is detected by evaluation at the Weyl vector.
The positive half of the adjoint table therefore indexes the entire
Weyl sine product, with precisely the integral letter positions.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeE8
open DynkinType RootPairing
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
local notation "Z" => Equiv.symm (dynkinCoordinates E₈)
local notation "R" => rootPairing E₈ ℝ
local notation "O" => Weight.vacuum E₈ 0
variable {k : ℕ}

private theorem root_position (i : (E₈.realisation ℝ).idx) (j : Fin 120)
    (he : (R).coroot i = ((Z) (eps j)).val) (a : Weight E₈ k) :
    (R).root' i a.shifted = (position a.val j : ℝ) := by
  have e : E₈.levelForm.form ((R).coroot i) ((R).coroot i) = 2 := by
    rw [he]
    exact pair_letter j
  rw [E₈.levelForm.root_apply_of_length_two e,he]
  exact pair_shifted a.val j

theorem eps_root (j : Fin 120) :
    ∃ i : E₈.PositiveRoot, (R).coroot i = ((Z) (eps j)).val := by
  obtain ⟨i,hi⟩ := step_coroot (true,j)
  change (R).coroot i = ((Z) (eps j)).val at hi
  let := (R).indexNeg
  rcases RootPairing.Base.IsPos.or_neg (E₈.base ℝ) i with p|p
  · exact ⟨⟨i,p⟩,hi⟩
  have hp : 0 < (R).root' (-i) (O).shifted := ((O).rootValue_mem ⟨-i,p⟩).1
  simp only [root',root_neg_index,map_neg,LinearMap.neg_apply,neg_pos] at hp
  have h : (R).root' i (O).shifted < 0 := hp
  rw [root_position i j hi (O)] at h
  exact ((not_lt.mpr (Int.cast_nonneg (position_positive (O) j).le)) h).elim

theorem root_eps (i : E₈.PositiveRoot) :
    ∃ j : Fin 120, (R).coroot i = ((Z) (eps j)).val := by
  obtain ⟨⟨s,j⟩,e⟩ := coroot_step i.val
  cases s
  · change (R).coroot i = ((Z) (-eps j)).val at e
    rw [point_neg,Submodule.coe_neg] at e
    have norm : E₈.levelForm.form ((R).coroot i) ((R).coroot i) = 2 := by
      rw [e,LinearMap.map_neg₂,map_neg,neg_neg]
      exact pair_letter j
    have pos : 0 < (R).root' i (O).shifted := ((O).rootValue_mem i).1
    rw [E₈.levelForm.root_apply_of_length_two norm,e,map_neg,
      show E₈.levelForm.form (O).shifted ((Z) (eps j)) = (position (O).val j : ℝ)
        from pair_shifted _ _,neg_pos] at pos
    exact ((not_lt.mpr (Int.cast_nonneg (position_positive (O) j).le)) pos).elim
  · exact ⟨j,e⟩

theorem positiveRoots :
    ∃ e : Fin 120 ≃ E₈.PositiveRoot, ∀ k (a : Weight .E₈ k) (j : Fin 120),
      a.rootExponent (e j) = position a.val j := by
  choose f hf using eps_root
  have bij : Function.Bijective f := by
    constructor
    · intro i j e
      have g : (Z) (eps i) = (Z) (eps j) := Subtype.ext
        ((hf i).symm.trans (by rw [e,hf]))
      have m : (true,i) = (true,j) := step_injective ((Z).injective g)
      exact congrArg Prod.snd m
    · intro i
      obtain ⟨j,hj⟩ := root_eps i
      exact ⟨j,Subtype.ext ((R).coroot.injective ((hf j).trans hj.symm))⟩
  refine ⟨Equiv.ofBijective f bij,?_⟩
  intro l a j
  change a.rootExponent (f j) = _
  apply Int.cast_injective (α := ℝ)
  rw [a.cast_rootExponent,show E₈.lacing = 1 by decide,Nat.cast_one,one_mul]
  exact root_position _ _ (hf j) a

end CatLib.WZW.TypeE8

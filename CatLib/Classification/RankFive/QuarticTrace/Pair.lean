/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:38:26 +08:00
-/
module

public import CatLib.Classification.RankFive.QuarticTrace.Descent

/-!
# The square of a quadratic Fourier coefficient

For a partition into two pairs, let `x` be the difference of the pair sums
and `y` their product. If the Galois action preserves the unordered pairs
and exchanges them, then a nonzero `x` has nonsquare integral square.
Using `x² + 4y = t²` retains the factor four in the modulus.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive
open CategoryTheory MonoidalCategory IntrinsicSphericalization FusionCenter
  CharacterProjector InducedUnit BalancedCover CentralInvolution SphericalCharacter
open scoped Classical CatLib.BalancedCover.Cover
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 820000
set_option synthInstance.maxSize 4096

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

local notation "G" => (ℂ ≃ₐ[ℚ] ℂ)

variable [Fintype (SimpleClass (Cover C))]
variable [Fintype (signedGrothendieckRing C →+* ℂ)]
attribute [local instance] dimensionField_finite dimensionField_isAbelianGalois
local notation "Γ" => (dimensionField C ≃ₐ[ℚ] dimensionField C)

variable {γ : G}

open QuarticTrace
namespace QuarticDeficit
variable (p : QuarticDeficit C γ)

private theorem pair_product (w : Fin 4 ≃ Γ) (i : Fin 4) (hi : i ≠ 0) :
    ∃ y : ℝ, p.order.Represents (↑(4*p.r^2 : ℕ)) y ∧ 0 < y ∧
      coeff (p.ratio ∘ w) i ^ 2 + 4*y = (∑ j, p.ratio (w j)) ^ 2 := by
  let x := p.ratio (w 0) + p.ratio (w i)
  let z := ∑ j, p.ratio (w j) - x
  have pos (j : Fin 4) := p.ratio_pos (w j)
  have rep (j : Fin 4) := p.represents_ratio (w j)
  have hz : p.order.Represents (↑(p.r+p.r : ℕ)) z ∧ 0 < z := by
    dsimp [z,x]
    rw [Fin.sum_univ_four]
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl|rfl|rfl|rfl
    · exact (hi rfl).elim
    · convert And.intro ((rep 2).add_real (rep 3)) (add_pos (pos 2) (pos 3)) using 2 <;> push_cast <;> ring
    · convert And.intro ((rep 1).add_real (rep 3)) (add_pos (pos 1) (pos 3)) using 2 <;> push_cast <;> ring
    · convert And.intro ((rep 1).add_real (rep 2)) (add_pos (pos 1) (pos 2)) using 2 <;> push_cast <;> ring
  refine ⟨x*z,?_,mul_pos (add_pos (pos 0) (pos i)) hz.2,?_⟩
  · rw [show 4*p.r^2 = (p.r+p.r)*(p.r+p.r) by ring]
    exact ((rep 0).add_real (rep i)).mul_real hz.1
  · simp only [coeff,Function.comp_apply,z,x]
    ring

private theorem nonsquare_of_flip {x : ℝ} {n : ℕ} (ne : x ≠ 0) (eq : x^2 = n)
    (τ : G) (flip : τ (x : ℂ) = -(x : ℂ)) : ¬ IsSquare n := by
  rintro ⟨m,rfl⟩
  rw [Nat.cast_mul,← sq] at eq
  have fixed : τ (x : ℂ) = (x : ℂ) := by
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ eq with h|h <;> simp [h]
  rw [fixed] at flip
  have zero : (x : ℂ) = 0 := by linear_combination flip / 2
  exact ne (by exact_mod_cast zero)

theorem pair_square (w : Fin 4 ≃ Γ) {t : ℕ} (tr : ∑ j, p.ratio (w j) = (t : ℝ))
    (i : Fin 4) (hi : i ≠ 0) (ne : coeff (p.ratio ∘ w) i ≠ 0)
    (stable : ∀ τ : G, τ (coeff (p.ratio ∘ w) i : ℂ) ^ 2 = (coeff (p.ratio ∘ w) i : ℂ) ^ 2)
    (s : G) (flip : s (coeff (p.ratio ∘ w) i : ℂ) = -(coeff (p.ratio ∘ w) i : ℂ)) :
    ∃ n : ℕ, coeff (p.ratio ∘ w) i ^ 2 = n ∧ ¬ IsSquare n ∧ n + 16*p.r^2 ≡ t^2 [MOD 4*p.b] := by
  obtain ⟨y,rep,pos,eq⟩ := p.pair_product w i hi
  rw [tr] at eq
  have fixed (τ : G) : τ (y : ℂ) = (y : ℂ) := by
    have id := congrArg Complex.ofReal eq
    push_cast at id
    have h := congrArg τ id
    simp only [map_add,map_pow,stable,map_mul,map_ofNat,map_natCast] at h
    exact mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0) (add_left_cancel (h.trans id.symm))
  obtain ⟨m,_,val,mod⟩ := rep.natural pos fixed
  rw [val] at eq
  have le : 4*m ≤ t^2 := by
    exact_mod_cast (show 4*(m:ℝ) ≤ (t:ℝ)^2 by rw [← eq]; exact le_add_of_nonneg_left (sq_nonneg _))
  have sqval : coeff (p.ratio ∘ w) i ^ 2 = ((t^2-4*m : ℕ) : ℝ) := by
    rw [Nat.cast_sub le,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat]
    exact eq_sub_of_add_eq eq
  refine ⟨_,sqval,nonsquare_of_flip ne sqval s flip,?_⟩
  have h := (mod.mul_left' 4).symm.add_left (t^2-4*m)
  rwa [Nat.sub_add_cancel le,show 4*(4*p.r^2) = 16*p.r^2 by ring] at h

end QuarticDeficit
end CatLib.RankFive

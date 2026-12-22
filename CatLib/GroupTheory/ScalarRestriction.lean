/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 11:52:54 +08:00
-/
module

public import CatLib.GroupTheory.AlternatingH2
public import CatLib.GroupTheory.OuterCohomology

/-! # Scalar multipliers under a power automorphism induced by conjugation -/

@[expose] public section
noncomputable section
namespace CatLib.ScalarCocycle
universe u
variable {G H A : Type u} [Group G] [CommGroup A]
section
variable [Group H] (f : H →* G)

def along (j : scalarCocycles G A) : scalarCocycles H A :=
  ⟨fun a b => j.val (f a) (f b), by
    intro a b c
    change j.val (f (a*b)) (f c) * j.val (f a) (f b) = j.val (f b) (f c) * j.val (f a) (f (b*c))
    rw [map_mul,map_mul]
    exact law j _ _ _⟩

theorem along_inner (g : G) (j : scalarCocycles G A) :
    classes H A (along f (pull (MulAut.conj g) j)) = classes H A (along f j) := by
  obtain ⟨s,h⟩ := (classes_eq_iff _ _).mp (pull_inner g j)
  apply (classes_eq_iff _ _).mpr
  refine ⟨s ∘ f,fun a b => ?_⟩
  simp only [Function.comp_apply,map_mul]
  exact h _ _

end

variable [CommGroup H] (f : H →* G) [RootableBy A ℕ]

/-- A scalar dilation whose square is nontrivial on a prime-order
line kills the restriction of every multiplier to the elementary abelian group. -/
theorem along_power {q : ℕ} (prime : q.Prime) (exp : ∀ x : H, x^q = 1)
    (g : G) (i : ℕ) (dil : ∀ x : H, MulAut.conj g (f x) = f (x^i))
    (ne : (i : ZMod q)^2 ≠ 1) (j : scalarCocycles G A) :
    classes H A (along f j) = 1 := by
  let B := (pairing (along f j)).val
  have trivial (x y : H) : B x y = 1 := by
    have e := congrArg (fun P : alternatingPairs H A => P.val x y)
      ((pairing_eq_iff _ _).mpr (along_inner f g j))
    change j.val (MulAut.conj g (f y)) (MulAut.conj g (f x)) /
      j.val (MulAut.conj g (f x)) (MulAut.conj g (f y)) = B x y at e
    rw [dil,dil] at e
    change B (x^i) (y^i) = B x y at e
    rw [map_pow,map_pow,MonoidHom.pow_apply,← pow_mul] at e
    have d := orderOf_dvd_of_pow_eq_one (show B x y ^ q = 1 by rw [← map_pow,exp,map_one])
    rcases (Nat.dvd_prime prime).mp d with h|h
    · exact orderOf_eq_one_iff.mp h
    exfalso
    apply ne
    rw [sq,← Nat.cast_mul,← Nat.cast_one (R := ZMod q),ZMod.natCast_eq_natCast_iff]
    rw [← h]
    exact pow_eq_pow_iff_modEq.mp (e.trans (pow_one _).symm)
  rw [← map_one (classes H A),← pairing_eq_iff]
  ext x y
  exact (trivial x y).trans (div_self' (1 : A)).symm

end CatLib.ScalarCocycle
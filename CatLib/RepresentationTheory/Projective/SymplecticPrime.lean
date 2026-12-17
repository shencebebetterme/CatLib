/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 22:11:46 +08:00
-/
module

public import CatLib.GroupTheory.SymplecticSmall
public import CatLib.RepresentationTheory.Projective.HowlettIsaacs

/-! # Howlett–Isaacs Theorem 2.1 in symplectic rank at least three

Every central quotient is covered. No order formula for the symplectic
group or classification of its subgroups is required.
-/

public section
namespace CatLib.HasHowlettIsaacsPrime

open Matrix Subgroup SymplecticPrime

universe w
variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [Field F] [Finite F]

/-- The simple-group input for any central quotient of a finite
symplectic group of rank at least three. -/
theorem symplectic_quotient (N : Subgroup (symplecticGroup ι F)) [N.Normal]
    (cent : N ≤ center (symplecticGroup ι F)) (hn : 3 ≤ Nat.card ι) :
    HasHowlettIsaacsPrime.{w} (symplecticGroup ι F ⧸ N) := by
  suffices ∃ p : ℕ, p.Prime ∧ p ∣ Nat.card (symplecticGroup ι F ⧸ N) ∧
      SatisfiesMp.{w} (symplecticGroup ι F ⧸ N) p ∧ SatisfiesCp (symplecticGroup ι F ⧸ N) p by
    obtain ⟨p,hp,d,mp,cp⟩ := this
    have : Fact p.Prime := ⟨hp⟩
    exact ⟨p,hp,d,mp.central,cp⟩
  by_cases h : 2 < Nat.card F ∨ 5 ≤ Nat.card ι
  · exact central_quotient N cent hn h
  have low : 2 ≤ Nat.card F := Finite.one_lt_card
  have q : Nat.card F = 2 := by omega
  rcases (by omega : Nat.card ι = 3 ∨ Nat.card ι = 4) with n | n
  · exact ⟨5, by decide, binary_three N cent n q⟩
  · exact ⟨7, by decide, binary_four N cent n q⟩

/-- Projective symplectic groups over every finite field in ranks ≥ 3. -/
theorem projectiveSymplecticGroup (ι F : Type*) [Fintype ι] [DecidableEq ι]
    [Field F] [Finite F] (hn : 3 ≤ Nat.card ι) :
    HasHowlettIsaacsPrime.{w} (ProjectiveSymplecticGroup ι F) :=
  symplectic_quotient _ le_rfl hn

/-- The usual model PSp₂ₙ(F). -/
theorem psp_of_three_le (F : Type*) [Field F] [Finite F] {n : ℕ} (hn : 3 ≤ n) :
    HasHowlettIsaacsPrime.{w} (ProjectiveSymplecticGroup (Fin n) F) :=
  projectiveSymplecticGroup _ F (by simpa)

end CatLib.HasHowlettIsaacsPrime

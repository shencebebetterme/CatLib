/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 22:18:08 +08:00
-/
module

public import CatLib.RepresentationTheory.Projective.SymplecticPrime
public import CatLib.GroupTheory.SymplecticEven

/-! # Howlett–Isaacs Theorem 2.1 for projective symplectic groups in rank at least two -/

public section
namespace CatLib.HasHowlettIsaacsPrime

open Matrix Subgroup SymplecticPrime
universe w
variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [Field F] [Finite F]

/-- The prime criterion for any central symplectic quotient in rank two. -/
theorem rank_two (N : Subgroup (symplecticGroup ι F)) [N.Normal]
    (cent : N ≤ center (symplecticGroup ι F)) (hn : Nat.card ι = 2) (hq : 2 < Nat.card F) :
    HasHowlettIsaacsPrime.{w} (symplecticGroup ι F ⧸ N) := by
  suffices ∃ p : ℕ, p.Prime ∧ p ∣ Nat.card (symplecticGroup ι F ⧸ N) ∧
      SatisfiesMp.{w} (symplecticGroup ι F ⧸ N) p ∧ SatisfiesCp (symplecticGroup ι F ⧸ N) p by
    obtain ⟨p,hp,d,mp,cp⟩ := this
    have : Fact p.Prime := ⟨hp⟩
    exact ⟨p,hp,d,mp.central,cp⟩
  rcases Nat.even_or_odd (Nat.card F) with h | h
  · exact even_two N cent hn (by obtain ⟨k,hk⟩ := h; omega) h
  · exact odd_two N cent hn h

/-- All symplectic central quotients in the simple range of rank at least two. -/
theorem symplectic (N : Subgroup (symplecticGroup ι F)) [N.Normal]
    (cent : N ≤ center (symplecticGroup ι F))
    (hr : 3 ≤ Nat.card ι ∨ Nat.card ι = 2 ∧ 2 < Nat.card F) :
    HasHowlettIsaacsPrime.{w} (symplecticGroup ι F ⧸ N) := by
  rcases hr with h | ⟨hn,hq⟩
  · exact symplectic_quotient N cent h
  · exact rank_two N cent hn hq

/-- The standard model for projective symplectic groups. -/
theorem psp (F : Type*) [Field F] [Finite F] {n : ℕ}
    (hn : 3 ≤ n ∨ n = 2 ∧ 2 < Nat.card F) :
    HasHowlettIsaacsPrime.{w} (ProjectiveSymplecticGroup (Fin n) F) :=
  symplectic _ le_rfl (by simpa using hn)

end CatLib.HasHowlettIsaacsPrime

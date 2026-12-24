/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 12:15:27 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketCore

/-! # A dimension obstruction to equal translates of a moving plane -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord.PacketTest
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

namespace Extremal

variable {S : Finset ℕ} {p q i j k x y : S} {A : Finset S}
    {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {M : S → End ℂ W} {I : Submodule ℂ W}

variable {E : S → Submodule ℂ W}

/-- The image arrangement in a packet of minimum dimension. -/
structure Thin (A : Finset S) (E : S → Submodule ℂ W) (I : Submodule ℂ W) : Prop where
  large : 5 ≤ A.card
  dim : finrank ℂ W = A.card
  line : finrank ℂ I = 1
  common : ∀ j ∈ A, I ≤ E j
  rank : ∀ j ∈ A, finrank ℂ (E j) ≤ 2
  total : A.sup E = ⊤

theorem Thin.sup_dim (h : Thin A E I) {X Y : Submodule ℂ W} (a : I ≤ X) (b : I ≤ Y) :
    finrank ℂ ↥(X ⊔ Y) + 1 ≤ finrank ℂ X + finrank ℂ Y := by
  have k := Submodule.finrank_mono (le_inf a b)
  rw [h.line] at k
  exact (Nat.add_le_add_left k _).trans_eq (Submodule.finrank_sup_add_finrank_inf_eq X Y)

theorem Thin.rigid (h : Thin A E I) (hx : x ∈ A)
    {F V : Submodule ℂ W} (fi : I ≤ F) (fr : finrank ℂ F ≤ 2)
    (hj : j ∈ A) (pivot : V ≤ E x ⊔ E j)
    (cover : ∀ i ∈ A, E i ≤ E x ∨ E i ≤ F ∨ V ≤ E x ⊔ E i) : V ≤ E x := by
  by_contra bad
  have strict : E x < E x ⊔ V := lt_of_le_not_ge le_sup_left (fun a => bad (le_sup_right.trans a))
  have gap := Submodule.finrank_lt_finrank_of_lt strict
  have same (i) (hi : i ∈ A) (sub : V ≤ E x ⊔ E i) : E x ⊔ V = E x ⊔ E i := by
    apply Submodule.eq_of_le_of_finrank_le (sup_le le_sup_left sub)
    have := h.sup_dim (h.common x hx) (h.common i hi)
    have := h.rank i hi
    omega
  have total : (E x ⊔ V) ⊔ F = ⊤ := by
    apply top_unique
    rw [← h.total]
    apply Finset.sup_le
    intro i hi
    rcases cover i hi with t|t|t
    · exact le_sup_of_le_left (le_sup_of_le_left t)
    · exact le_sup_of_le_right t
    rw [same i hi t]
    exact le_sup_of_le_left le_sup_right
  have bound := h.sup_dim (X := E x ⊔ V) ((h.common x hx).trans le_sup_left) fi
  rw [total,finrank_top,h.dim,same j hj pivot] at bound
  have := h.sup_dim (h.common x hx) (h.common j hj)
  have := h.rank x hx
  have := h.rank j hj
  have := h.large
  omega

end Extremal
end CatLib.Frobenius.External.Chord.PacketTest

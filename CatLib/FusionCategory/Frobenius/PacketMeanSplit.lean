/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 13:28:11 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketMeanEnergy

/-! # A bounded representation splits off the common fixed vectors -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord.PacketTest.TwoGenerators
open Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable {G V E : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (ρ : G → End ℂ V) (mul : ∀ a b v, ρ (a*b) v = ρ a (ρ b v))
    (unit : ∀ v, ρ 1 v = v) (L : V ≃ₗ[ℂ] E)
    (bdd : ∀ v, ∃ C : ℝ, ∀ g, ‖L (ρ g v)‖ ≤ C)
    (p q : G)


def laplacian : End ℂ V := (ρ p - 1) + (ρ q - 1)

include mul unit bdd

/-- A nonzero common fixed vector cannot be a sum of the two displacements
of one point. Repeated averaging would produce a linearly growing sequence. -/
theorem no_drift (v d : V) (hp : ρ p d = d) (hq : ρ q d = d)
    (he : laplacian ρ p q v = d) : d = 0 := by
  change (ρ p v - v) + (ρ q v - v) = d at he
  let w (i : ℕ) := v + v + i • d
  obtain ⟨C,hC⟩ := bdd (w 0)
  have bound (i : ℕ) (g : G) : ‖L (ρ g (w i))‖ ≤ C := by
    induction i generalizing g with
    | zero => exact hC g
    | succ i ih =>
      have e : ρ p (w i) + ρ q (w i) = w (i+1) + w (i+1) := by
        simp only [w,map_add,map_nsmul,hp,hq,add_nsmul,one_nsmul]
        rw [← he]
        abel
      have a := norm_add_le (L (ρ (g*p) (w i))) (L (ρ (g*q) (w i)))
      have b := a.trans (add_le_add (ih (g*p)) (ih (g*q)))
      rw [mul,mul,← map_add,← map_add,e,map_add,map_add,← two_smul ℂ,norm_smul] at b
      norm_num at b
      linarith
  by_contra ne
  have pos := norm_pos_iff.mpr (show L d ≠ 0 from fun h => ne (L.injective (h.trans (map_zero L).symm)))
  obtain ⟨i,hi⟩ := exists_nat_gt ((C + ‖L (v+v)‖) / ‖L d‖)
  have upper := bound i 1
  rw [unit] at upper
  have plus := (norm_sub_le (L (w i)) (L (v+v))).trans (add_le_add upper (le_refl _))
  rw [← map_sub,show w i - (v+v) = i • d by unfold w; abel,map_nsmul,
    ← Nat.cast_smul_eq_nsmul ℂ,norm_smul,Complex.norm_natCast] at plus
  exact ((div_lt_iff₀ pos).mp hi).not_ge plus

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ E]

theorem split (u : V) :
    ∃ a v : V, ρ p a = a ∧ ρ q a = a ∧ u = a + (ρ p v - v) + (ρ q v - v) := by
  let D := laplacian ρ p q
  have fix (x : V) (hx : x ∈ LinearMap.ker D) : ρ p x = x ∧ ρ q x = x := by
    apply harmonic ρ mul unit L bdd p q x
    change (ρ p x - x) + (ρ q x - x) = 0 at hx
    rw [sub_add_sub_comm,sub_eq_zero] at hx
    exact hx
  have dis : LinearMap.range D ⊓ LinearMap.ker D = ⊥ := by
    apply bot_unique
    rintro _ ⟨⟨v,rfl⟩,h⟩
    obtain ⟨hp,hq⟩ := fix _ h
    exact no_drift ρ mul unit L bdd p q v _ hp hq rfl
  have full : LinearMap.range D ⊔ LinearMap.ker D = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have h := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range D) (LinearMap.ker D)
    rwa [dis,finrank_bot,add_zero,D.finrank_range_add_finrank_ker] at h
  obtain ⟨_,⟨v,rfl⟩,a,ha,e⟩ := Submodule.mem_sup.mp
    (show u ∈ LinearMap.range D ⊔ LinearMap.ker D by rw [full]; trivial)
  refine ⟨a,v,(fix a ha).1,(fix a ha).2,?_⟩
  rw [← e,add_comm (D v),add_assoc]
  rfl

end CatLib.Frobenius.External.Chord.PacketTest.TwoGenerators

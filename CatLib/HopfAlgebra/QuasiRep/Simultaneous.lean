/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 20:19:18 +08:00
-/
module

public import CatLib.HopfAlgebra.QuasiRep.SchemeProjection

/-! # Simultaneous trivialization of a regular cocycle on two factors -/

@[expose] public section
noncomputable section
namespace CatLib.CoordinateCocycle
open TensorProduct QuasiBialgebra QuasiBialgebra.Character WithConv
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 65536
set_option synthInstance.maxHeartbeats 250000
universe u
variable {k A B C : Type u} [Field k] [CommRing A] [CommRing B] [CommRing C]
    [HopfAlgebra k A] [HopfAlgebra k B] [HopfAlgebra k C]
    (f : A →ₐc[k] B) (g : A →ₐc[k] C)

variable (e : Function.Bijective (productMap f g))
    (J : (B ⊗[k] B)ˣ) (K : (C ⊗[k] C)ˣ)
    {R : Type u} [CommRing R] [Bialgebra k R]
local notation "Z" => WithConv (A →ₐ[k] R)

/-- Multiply the trivializing cochains after pulling them back along the
two scheme projections. -/
def combined : (A ⊗[k] A)ˣ := onPairs (fst f g e) J * onPairs (snd f g e) K

theorem combined_apply (a b : Z) :
    cochain (combined f g e J K) a b =
      cochain J (pull (fst f g e) a) (pull (fst f g e) b) *
      cochain K (pull (snd f g e) a) (pull (snd f g e) b) := by
  rw [← pairs_apply,← pairs_apply]
  exact map_mul (Units.map (eval₂ a b).toMonoidHom) _ _

theorem combined_balanced (h : Balanced J) (t : Balanced K) :
    Balanced (combined f g e J K) := by
  intro R _ _ a b
  rw [combined_apply,combined_apply,(proj_unit (R:=R) f g e).1,(proj_unit (R:=R) f g e).2,
    h R _ (pull (fst f g e) b),t R _ (pull (snd f g e) b)]

private theorem restriction_point (L : (A ⊗[k] A)ˣ) (u : Rˣ)
    (h : ∀ a b : WithConv (B →ₐ[k] R),
      cochain L (pull f.toAlgHom a) (pull f.toAlgHom b) = cochain J a b * u)
    (a b c : WithConv (B →ₐ[k] R)) :
    pointValues (onTriples f.toAlgHom (boundary L)) a b c = pointValues (boundary J) a b c := by
  rw [triples_apply,boundary_apply,boundary_apply]
  simp only [associatorCoboundary,← pull_mul,h]
  rw [mul_mul_mul_comm _ u _ u, mul_mul_mul_comm (cochain J (a*b) c) u _ u,
    mul_div_mul_right_eq_div]

/-- A constant factor left by the other projection disappears from
the coboundary. Equality is tested at the universal triple. -/
theorem restriction_boundary (L : (A ⊗[k] A)ˣ)
    (h : ∀ (R : Type u) [CommRing R] [Bialgebra k R], ∃ u : Rˣ,
      ∀ a b : WithConv (B →ₐ[k] R),
        cochain L (pull f.toAlgHom a) (pull f.toAlgHom b) = cochain J a b * u) :
    onTriples f.toAlgHom (boundary L) = boundary J := by
  apply Units.ext
  apply point₃
  intro a b c
  obtain ⟨u,hu⟩ := h (B ⊗[k] (B ⊗[k] B))
  exact congrArg Units.val (restriction_point f J L u hu a b c)

/-- The same representative works for both closed subgroups. -/
theorem simultaneous (ω : CoordinateCocycle k A) (h : ω.TrivialClassOn f)
    (t : ω.TrivialClassOn g) (e : Function.Bijective (productMap f g)) :
    ∃ L : (A ⊗[k] A)ˣ, ∃ d : Balanced L,
      onTriples f.toAlgHom (ω.adjust L d).val = 1 ∧
      onTriples g.toAlgHom (ω.adjust L d).val = 1 := by
  obtain ⟨J,h⟩ := h
  obtain ⟨K,t⟩ := t
  refine ⟨combined f g e J K, combined_balanced f g e J K (balanced_of_restriction ω f h)
    (balanced_of_restriction ω g t),?_,?_⟩
  · rw [adjust_val,map_div,h,div_eq_one]
    symm
    apply restriction_boundary
    intro R _ _
    refine ⟨cochain K (1 : WithConv (C →ₐ[k] R)) 1,fun a b => ?_⟩
    rw [combined_apply,(proj_fst f g e a).1,(proj_fst f g e a).2,
      (proj_fst f g e b).1,(proj_fst f g e b).2]
  · rw [adjust_val,map_div,t,div_eq_one]
    symm
    apply restriction_boundary
    intro R _ _
    refine ⟨cochain J (1 : WithConv (B →ₐ[k] R)) 1,fun a b => ?_⟩
    rw [combined_apply,(proj_snd f g e a).1,(proj_snd f g e a).2,
      (proj_snd f g e b).1,(proj_snd f g e b).2,mul_comm]

end CatLib.CoordinateCocycle

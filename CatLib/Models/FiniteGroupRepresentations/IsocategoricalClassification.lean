/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 06:37:29 +08:00
-/
module

public import CatLib.Models.FiniteGroupRepresentations.SymmetricTwist
public import CatLib.GroupTheory.IsocategoricalReduction
public import CatLib.GroupTheory.IsocategoricalOrder

/-! # Isocategorical finite groups, Etingof–Gelaki Theorem 1.3 -/

@[expose] public section
noncomputable section
namespace CatLib.Isocategorical
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {G : Type} [Group G]
open CategoryTheory MonoidalCategory
variable [Finite G] {H J : Type} [Group H] [Finite H] [Group J] [Finite J]

theorem of_equiv (i : G ≃* H) : Isocategorical G H := by
  let E := Action.resEquiv (FGModuleCat ℂ) i.symm
  let m : E.functor.Monoidal := Functor.CoreMonoidal.toMonoidal {
    εIso := Iso.refl _
    μIso := fun _ _ => Iso.refl _
    μIso_hom_natural_left := by intros; rw [Iso.refl_hom, Iso.refl_hom,
      Category.comp_id, Category.id_comp]; rfl
    μIso_hom_natural_right := by intros; rw [Iso.refl_hom, Iso.refl_hom,
      Category.comp_id, Category.id_comp]; rfl
    associativity := by intros; simp; rfl
    left_unitality := by intros; simp; rfl
    right_unitality := by intros; simp; rfl }
  exact ⟨E,⟨by intros; rfl⟩,m,⟨by intros; rfl⟩⟩

theorem trans (h : Isocategorical G H) (t : Isocategorical H J) : Isocategorical G J := by
  obtain ⟨E,_,_,_⟩ := h
  obtain ⟨L,_,_,_⟩ := t
  exact ⟨E.trans L,inferInstanceAs (E.functor ⋙ L.functor).Additive,
    inferInstanceAs (E.functor ⋙ L.functor).Monoidal,
    inferInstanceAs ((E.functor ⋙ L.functor).Linear ℂ)⟩

/-- All choices of the cochains for the recovered pairing give a presentation.
The odd-power change of cochains then permits restriction to a 2-subgroup. -/
theorem presentation (h : Isocategorical G H) :
    ∃ (D : Datum G) (m : ℕ) (_ : Nat.card D.A = 2^(2*m)) (S : D.System),
      Nonempty (H ≃* S.Twist) := by
  let := Fintype.ofFinite G
  obtain ⟨E,_,_,_⟩ := h
  let D := recovered E
  obtain ⟨S⟩ := D.exists_system
  obtain ⟨r,n,odd,e⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.card_pos (α := D.A)).ne'
  have hp := D.two_group n e
  obtain ⟨m,card⟩ := (D.reduced n odd hp).card_two hp
  obtain ⟨i⟩ := group_recovered E (S.raised n odd)
  exact ⟨D.reduced n odd hp,m,card,S.reduce n odd hp,⟨i.trans (S.reduction n odd hp)⟩⟩

/-- Etingof–Gelaki Theorem 1.3, in group-theoretical terms. -/
theorem classification : Isocategorical G H ↔
    ∃ (D : Datum G) (m : ℕ) (_ : Nat.card D.A = 2^(2*m)) (S : D.System),
      Nonempty (H ≃* S.Twist) := by
  refine ⟨presentation,?_⟩
  rintro ⟨D,m,_,S,⟨i⟩⟩
  exact S.isocategorical.trans (of_equiv i.symm)

end CatLib.Isocategorical

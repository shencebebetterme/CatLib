/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 02:32:46 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Relative.CoverLine

/-! # The distinguished indecomposable summand of a free object

The nonvanishing test in FGS Remark 2.14 characterizes the cover
up to isomorphism over the target, independently of a decomposition.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {C D : Type*} [Category* C] [Category* D] [Abelian C]
  {U : C ⥤ D} {P Q V : C} {p : P ⟶ V} {q : Q ⟶ V}
open Module
variable [Preadditive D] {L : D ⥤ C} (a : L ⊣ U)
  (k : Type*) [Field k] [Linear k C] [Linear k D] [U.Linear k]
  (one : finrank k (U.obj V ⟶ U.obj V) = 1)

attribute [local instance] Abelian.hasFiniteBiproducts

private theorem fix_of_scalar {C : Type*} [Category* C] [Preadditive C] [Linear k C]
    {P Q V : C} (r : Retract P Q) (q : Q ⟶ V) (ne : r.i ≫ q ≠ 0)
    (h : ∃ x : k, x • q = r.r ≫ r.i ≫ q) : r.r ≫ r.i ≫ q = q := by
  obtain ⟨x, hx⟩ := h
  have hx1 : x = 1 := by
    apply smul_left_injective k ne
    change x • (r.i ≫ q) = (1 : k) • (r.i ≫ q)
    rw [← Linear.comp_smul, hx, r.retract_assoc, one_smul]
  rwa [hx1, one_smul, eq_comm] at hx

namespace IsRelativeCover

include a one

theorem indecomposable (c : IsRelativeCover U p) (finite : HasFiniteLength P) :
    Indecomposable P := by
  have := c.split
  refine ⟨fun z => split_ne_zero k one (p := p) (z.eq_zero_of_src _), ?_⟩
  intro Y Z e
  let r : Retract Y P := ⟨biprod.inl ≫ e.inv, e.hom ≫ biprod.fst, by simp⟩
  by_cases hz : r.i ≫ p = 0
  · left
    let t := 𝟙 P - r.r ≫ r.i
    have ht : IsIso t := c.minimal finite t (by
      dsimp [t]
      rw [Preadditive.sub_comp, assoc, hz, comp_zero, sub_zero, id_comp])
    have he : r.i = 0 := by
      apply (cancel_mono t).mp
      dsimp [t]
      rw [Preadditive.comp_sub, r.retract_assoc, comp_id, sub_self, zero_comp]
    exact (IsZero.iff_id_eq_zero _).mpr (by rw [← r.retract, he, zero_comp])
  · right
    have hf := fix_of_scalar k r p hz (c.scalar a k one finite _)
    have hi := c.minimal finite (r.r ≫ r.i) (by rw [assoc, hf])
    have ep := epi_of_epi r.r r.i
    have ei : IsIso r.i := isIso_of_mono_of_epi r.i
    apply (Biprod.isIso_inl_iff_isZero Y Z).mp
    have he : r.i ≫ e.hom = biprod.inl := by simp [r]
    rw [← he]
    infer_instance

theorem of_free_summand (c : IsRelativeCover U p) (finite : HasFiniteLength P)
    (r : Retract Q (L.obj (U.obj V))) (ind : Indecomposable Q)
    (ne : r.i ≫ a.counit.app V ≠ 0) :
    ∃ e : P ≅ Q, e.hom ≫ r.i ≫ a.counit.app V = p := by
  have fix := fix_of_scalar k r (a.counit.app V) ne (free_hom_scalar a k one _)
  let : IsSplitEpi (U.map (r.i ≫ a.counit.app V)) := by
    refine IsSplitEpi.mk' ⟨a.unit.app (U.obj V) ≫ U.map r.r, ?_⟩
    rw [assoc, ← U.map_comp, fix, a.right_triangle_components]
    rfl
  obtain ⟨s, hs, _⟩ := c.retract finite ((Bar.projective_free a _).of_retract r)
    (r.i ≫ a.counit.app V)
  have := c.split
  have nz : ¬ IsZero P := fun z => split_ne_zero k one (p := p) (z.eq_zero_of_src _)
  have : IsIso (s.i ≫ s.r) := by rw [s.retract]; infer_instance
  have := isIso_of_retract_of_indecomposable ind nz s.i s.r
  exact ⟨asIso s.i, hs⟩

end IsRelativeCover

end CatLib

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 03:59:22 +08:00
-/
module

public import CatLib.FusionCategory.Unitarity.Braiding.Bounds

/-! # The squared norm of a half-braiding attains a maximum -/
@[expose] public section
noncomputable section
open CategoryTheory Category MonoidalCategory
namespace CatLib.Unitary
open CStarCategory UnitaryMonoidalCategory
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [UnitaryFusionCategory C]
namespace Crossing
variable {V X Y : C} (c : HalfBraiding V)

def square (X : C) := (c.β X).hom ≫ dagger (c.β X).hom

theorem square_natural (f : X ⟶ Y) :
    V ◁ f ≫ square c Y = square c X ≫ V ◁ f := by
  have t := congrArg dagger (c.naturality (dagger f))
  simp only [DaggerCategory.dagger_comp,dagger_whiskerLeft,dagger_whiskerRight,
    DaggerCategory.dagger_dagger] at t
  rw [square,square,← Category.assoc,c.naturality,Category.assoc,← t,Category.assoc]

theorem square_bound {M : ℝ} (h : ∀ i : SimpleClass C,
    Positive ((M : ℂ) • 𝟙 (V ⊗ i.rep) - square c i.rep)) (X : C) :
    Positive ((M : ℂ) • 𝟙 (V ⊗ X) - square c X) := by
  let P := (M : ℂ) • 𝟙 (V ⊗ X) - square c X
  suffices k : Positive (P ≫ V ◁ 𝟙 X) by rw [whiskerLeft_id,comp_id] at k; exact k
  apply simple_resolution (IsMultifusionCategory.semisimple (k := ℂ) X) (fun f => Positive (P ≫ V ◁ f))
  · exact ⟨0,by simp⟩
  · intro f g a b
    rw [MonoidalPreadditive.whiskerLeft_add,Preadditive.comp_add]
    exact a.add b
  · intro i f
    have w : P ≫ V ◁ f = V ◁ f ≫ ((M : ℂ) • 𝟙 (V ⊗ i.rep) - square c i.rep) := by
      simp only [P,Preadditive.sub_comp,Linear.smul_comp,Preadditive.comp_sub,
        Linear.comp_smul,id_comp,comp_id,square_natural]
    rw [whiskerLeft_comp,← Category.assoc,w,Category.assoc,← dagger_whiskerLeft]
    exact (h i).sandwich _

theorem maximum [Simple V] :
    ∃ X : C, 0 < norm (square c X) ∧
      ∀ Y : C, Positive ((norm (square c X) : ℂ) • 𝟙 (V ⊗ Y) - square c Y) := by
  let := FiniteAbelianCategory.finite_simples (k := ℂ) (C := C)
  let := Fintype.ofFinite (SimpleClass C)
  let : Nonempty (SimpleClass C) := ⟨SimpleClass.of V⟩
  obtain ⟨i,_,t⟩ := Finset.exists_max_image Finset.univ (fun j : SimpleClass C =>
    norm (square c j.rep)) Finset.univ_nonempty
  have r := norm_nonneg (square c i.rep)
  have b := square_bound c (M := norm (square c i.rep)) fun j =>
    (order_bound (positive_square (c.β j.rep).hom) _ r).mp (t _ (Finset.mem_univ j))
  refine ⟨i.rep,lt_of_lt_of_le ?_ ((order_bound (positive_square (c.β (𝟙_ C)).hom) _ r).mpr
    (b (𝟙_ C))),b⟩
  refine lt_of_le_of_ne (norm_nonneg _) (Ne.symm ?_)
  intro t0
  have e := (comp_dagger_eq_zero_iff (c.β (𝟙_ C)).hom).mp
    ((CStarCategory.norm_eq_zero_iff _).mp t0)
  apply id_nonzero V
  have z := (c.β (𝟙_ C)).hom_inv_id.symm
  rw [e,Limits.zero_comp] at z
  simpa using congrArg (fun f => (ρ_ V).inv ≫ f ≫ (ρ_ V).hom) z

end Crossing

end CatLib.Unitary

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:07:22 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Unitary.Pointed
public import CatLib.TwoCategory.StateSum.Unitary.Scalar

/-! # Realizing the phase bicategory inside a C*-bicategory

Scalar extension is a dagger pseudofunctor. On every pair of parallel
1-cells it identifies the phase labels with precisely the unitary
2-isomorphisms. The two opposite orientations of a simplex are thus
adjoints in a genuine complex normed morphism space.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory
open CategoryTheory
open scoped Bicategory

namespace Unitary.Line
open Pointed Pointed.Pentagon
open scoped ComplexConjugate CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
variable {G : Type*}

/-- Include phases in the complex line on each space of 2-cells. -/
def embed (G : Type*) : Vertex G Circle ⥤ᵖ Line G where
  obj x := ⟨x.degree⟩
  map f := ⟨f.eq⟩
  map₂ u := (value u : ℂ)
  map₂_id _ := rfl
  map₂_comp _ _ := rfl
  mapId _ := unit
  mapComp _ _ := unit
  map₂_whisker_left _ _ _ u := by change (value u : ℂ) = 1 * ((value u : ℂ) * 1); simp
  map₂_whisker_right u _ := by change (value u : ℂ) = 1 * ((value u : ℂ) * 1); simp
  map₂_associator _ _ _ := by change (1 : ℂ) = 1 * (1 * (1 * (1 * 1))); simp
  map₂_left_unitor _ := by change (1 : ℂ) = 1 * (1 * 1); simp
  map₂_right_unitor _ := by change (1 : ℂ) = 1 * (1 * 1); simp

theorem embed_dagger (G : Type*) : DaggerPseudofunctor (embed G) where
  map u := phase_conjugate u
  unit _ := star_one ℂ
  compIso _ _ := star_one ℂ

/-- A unitary 2-isomorphism has a unit-norm coefficient. -/
theorem norm_unit {X Y : Line G} {f g : X ⟶ Y} {e : f ≅ g} (h : IsUnitaryIso e) :
    ‖read e.hom‖ = 1 := by
  have eq : ‖read e.hom‖ ^ 2 = 1 := by
    have d := CStarCategory.norm_comp_dagger e.hom
    rw [h,e.hom_inv_id] at d
    exact d.symm.trans (norm_one (α := ℂ))
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [eq,one_pow])

/-- The unitaries of the complex 2-cell space are exactly the source phases. -/
def unitaryEquiv {X Y : Vertex G Circle} (f g : X ⟶ Y) :
    (f ⟶ g) ≃ {e : (embed G).map f ≅ (embed G).map g // IsUnitaryIso e} where
  toFun u := ⟨(embed G).map₂Iso (cell (value u)),(embed_dagger G).preserves (phase_unitary _)⟩
  invFun e := (⟨read e.val.hom,mem_sphere_zero_iff_norm.mpr (norm_unit e.property)⟩ : Circle)
  left_inv _ := rfl
  right_inv _ := Subtype.ext (Iso.ext rfl)

/-- The action of a pentagonator on one quadruple inside the complex line. -/
def simplex [Group G] (M : Model G Circle) (a b c d : G) :=
  (unitaryEquiv _ _) (face M.pentagon a b c d)

theorem simplex_value [Group G] (M : Model G Circle) (a b c d : G) :
    read (simplex M a b c d).val.hom = (M.scalar a b c d : ℂ) := rfl

theorem simplex_reverse [Group G] (M : Model G Circle) (a b c d : G) :
    read (simplex M a b c d).val.inv = conj (M.scalar a b c d : ℂ) := by
  rw [← (simplex M a b c d).property]
  rfl

/-- The tensor pseudofunctor on scalar lines uses complex multiplication
on 2-cells, including zero and arbitrary nonunitary coefficients. -/
def tensor (G : Type*) [Monoid G] : Line G × Line G ⥤ᵖ Line G where
  obj x := ⟨x.1.degree * x.2.degree⟩
  map f := ⟨congrArg₂ (· * ·) f.1.eq f.2.eq⟩
  map₂ u := HMul.hMul (read u.1) (read u.2)
  map₂_id _ := one_mul (1 : ℂ)
  map₂_comp u v := mul_mul_mul_comm (read u.1) (read v.1) (read u.2) (read v.2)
  mapId _ := unit
  mapComp _ _ := unit
  map₂_whisker_left _ _ _ u := by
    change read u.1 * read u.2 = 1 * (read u.1 * read u.2 * 1)
    simp
  map₂_whisker_right u _ := by
    change read u.1 * read u.2 = 1 * (read u.1 * read u.2 * 1)
    simp
  map₂_associator _ _ _ := by change (1 : ℂ) * 1 = 1 * (1 * (1 * (1 * 1))); simp
  map₂_left_unitor _ := by change (1 : ℂ) * 1 = 1 * (1 * 1); simp
  map₂_right_unitor _ := by change (1 : ℂ) * 1 = 1 * (1 * 1); simp

theorem tensor_dagger (G : Type*) [Monoid G] : DaggerPseudofunctor (tensor G) where
  map u := by
    change star (read u.1) * star (read u.2) = star (read u.1 * read u.2)
    rw [star_mul,mul_comm]
  unit _ := star_one ℂ
  compIso _ _ := star_one ℂ

/-- Extending a tensor of phases gives the tensor of the two included 2-cells. -/
theorem embed_pair [Group G] {X X' Y Y' : Vertex G Circle}
    {f f' : X ⟶ X'} {g g' : Y ⟶ Y'} (u : f ⟶ f') (v : g ⟶ g') :
    read ((embed G).map₂ (pairCell u v)) =
      read ((tensor G).map₂ (a := ((embed G).obj X,(embed G).obj Y))
        (b := ((embed G).obj X',(embed G).obj Y'))
        (f := ((embed G).map f,(embed G).map g)) (g := ((embed G).map f',(embed G).map g'))
        ((embed G).map₂ u ×ₘ (embed G).map₂ v)) := rfl

end Unitary.Line
end CatLib.TwoCategory

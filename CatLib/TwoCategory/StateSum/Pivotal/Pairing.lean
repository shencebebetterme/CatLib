/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:57:30 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Pivotal.Planar
public import CatLib.TwoCategory.Components
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-! # Nondegenerate trace pairings by opening one strand

The section of a nonzero cap supplies a return coupon pairing to the
identity. Only semisimplicity of the loop category at the source is
used in the splitting step. This avoids dividing by a categorical
dimension. Compare Douglas–Reutter, Section 2.3.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum
open CategoryTheory Bicategory Limits

variable {B : Type*} [Bicategory B] {X Y : B} {f g : X ⟶ Y}

namespace Ambi
variable (a : Ambi g)

/-- Turn a coupon into an open cap `f ≫ g* ⟶ 𝟙 X`. -/
def capEquiv (f : X ⟶ Y) : (f ⟶ g) ≃ (f ≫ a.star ⟶ 𝟙 X) :=
  (Iso.homCongr (Iso.refl _) (λ_ g).symm).trans a.back.homEquiv₂.symm

/-- Turn a return coupon into an open cup `𝟙 X ⟶ f ≫ g*`. -/
def cupEquiv (f : X ⟶ Y) : (g ⟶ f) ≃ (𝟙 X ⟶ f ≫ a.star) :=
  (Iso.homCongr (λ_ g).symm (Iso.refl _)).trans a.out.homEquiv₂

theorem capEquiv_apply (u : f ⟶ g) :
    a.capEquiv f u = u ▷ a.star ≫ a.back.counit := by
  change a.back.homEquiv₂.symm (𝟙 f ≫ u ≫ (λ_ g).inv) = _
  rw [Bicategory.Adjunction.homEquiv₂_symm_apply]
  bicategory

theorem cupEquiv_apply (v : g ⟶ f) :
    a.cupEquiv f v = a.out.unit ≫ v ▷ a.star := by
  change a.out.homEquiv₂ ((λ_ g).hom ≫ v ≫ 𝟙 f) = _
  rw [Bicategory.Adjunction.homEquiv₂_apply]
  bicategory

/-- Sewing the cup and cap gives the trace of the two coupons. -/
theorem sew (u : f ⟶ g) (v : g ⟶ f) :
    a.cupEquiv f v ≫ a.capEquiv f u = a.left (v ≫ u) := by
  rw [cupEquiv_apply, capEquiv_apply, left, comp_whiskerRight, Category.assoc, Category.assoc]

variable [∀ X Y : B, Abelian (X ⟶ Y)] (k : Type*) [Field k]
  [∀ X Y : B, Linear k (X ⟶ Y)] [LocallyFiniteSemisimple k B]
include k in
/-- Each nonzero coupon has a return coupon with trace exactly `𝟙 (𝟙 X)`. -/
theorem exists_return [SimpleObject X] (u : f ⟶ g) (hu : u ≠ 0) :
    ∃ v : g ⟶ f, a.left (v ≫ u) = 𝟙 (𝟙 X) := by
  have nz : a.capEquiv f u ≠ 0 := by
    have z : a.capEquiv f 0 = 0 := by
      rw [capEquiv_apply, show (0 : f ⟶ g) ▷ a.star = 0 from
        (postcomp X a.star).map_zero _ _, zero_comp]
    exact fun w => hu ((a.capEquiv f).injective (w.trans z.symm))
  let := epi_of_nonzero_to_simple nz
  let := (LocallyFiniteSemisimple.semisimple (k := k) (f ≫ a.star)).isSplitEpi (a.capEquiv f u)
  refine ⟨(a.cupEquiv f).symm (section_ (a.capEquiv f u)), ?_⟩
  rw [← a.sew, Equiv.apply_symm_apply, IsSplitEpi.id]

end Ambi

variable (k : Type*) [Field k] [∀ X Y : B, Abelian (X ⟶ Y)] [∀ X Y : B, Linear k (X ⟶ Y)]
  [LocallyFiniteSemisimple k B]

/-- The planar pairing radical is zero whenever the source object is simple. -/
theorem Planar.radical_left (P : Planar B) [SimpleObject X] (f g : X ⟶ Y) :
    (P.leftTrace k X Y).radical f g = ⊥ := by
  apply eq_bot_iff.mpr
  intro u hu
  change u = 0
  by_contra nz
  obtain ⟨v,hv⟩ := (P.dual g).exists_return k u nz
  exact id_nonzero (𝟙 X) (hv.symm.trans ((P.cyclic_left v u).trans (hu v)))

variable [IsAlgClosed k]

/-- Scalar extraction at a simple object, inverse to `r ↦ r • 𝟙 (𝟙 X)`. -/
def scalar (X : B) [SimpleObject X] : (𝟙 X ⟶ 𝟙 X) ≃ₗ[k] k := by
  let := LocallyFiniteSemisimple.finite (k := k) X X
  exact ((AlgEquiv.ofBijective (Algebra.ofId k (End (𝟙 X)))
      (split_of_isAlgClosed _ k (𝟙 X))).toLinearEquiv ≪≫ₗ End.linearEquiv).symm

@[simp] theorem scalar_id (X : B) [SimpleObject X] :
    scalar k X (𝟙 (𝟙 X)) = 1 := by
  apply (scalar k X).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  change _ = ((algebraMap k (End (𝟙 X))) 1).asHom
  rw [map_one, End.one_asHom]

/-- The scalar trace of a strand starting at a simple object. -/
def Planar.trace (P : Planar B) (X Y : B) [SimpleObject X] : CyclicTrace k (X ⟶ Y) k where
  tr f := (scalar k X).toLinearMap.comp ((P.leftTrace k X Y).tr f)
  cyclic u v := congrArg (scalar k X) (P.cyclic_left u v)

/-- The scalar pairing `(u,v) ↦ tr (u ≫ v)` separates all coupons. -/
theorem Planar.radical (P : Planar B) [SimpleObject X] (f g : X ⟶ Y) :
    (P.trace k X Y).radical f g = ⊥ := by
  apply eq_bot_iff.mpr
  intro u hu
  rw [← P.radical_left k f g]
  intro v
  exact (scalar k X).injective ((hu v).trans (map_zero (scalar k X)).symm)

end CatLib.TwoCategory.StateSum

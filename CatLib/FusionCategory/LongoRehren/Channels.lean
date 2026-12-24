/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 22:26:19 +08:00
-/
module

public import CatLib.FusionCategory.Unitarity.PseudoUnitary
public import CatLib.FusionCategory.IsotypicBasis
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Orthonormal fusion channels

The Hilbert structure on maps out of a simple object is given by
composition with an adjoint. Resolving the identity in each such
space gives a single orthogonal decomposition of any object.
-/

@[expose] public section
noncomputable section
namespace CatLib.LongoRehren
open CategoryTheory Category MonoidalCategory Limits
open CStarCategory UnitaryMonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 850000
variable {C : Type*} [Category* C] [UnitaryFusionCategory C]

variable {S T X Y : C} [Simple S]

abbrev mult (S X : C) := Fin (Module.finrank ℂ (S ⟶ X))

def coeff (u v : S ⟶ X) := Semisimple.simpleScalar ℂ S (v ≫ dagger u)

theorem restore (u v : S ⟶ X) : coeff u v • 𝟙 S = v ≫ dagger u :=
  Semisimple.simpleScalar_smul_id ℂ _

theorem coeff_star (u v : S ⟶ X) : star (coeff v u) = coeff u v := by
  apply smul_left_injective ℂ (id_nonzero S)
  dsimp only
  rw [restore,← DaggerCategory.dagger_id S,← dagger_smul,restore,
    DaggerCategory.dagger_comp,DaggerCategory.dagger_dagger]

@[instance_reducible] def channelInner (S X : C) [Simple S] : InnerProductSpace.Core ℂ (S ⟶ X) where
  inner := coeff
  conj_inner_symm := coeff_star
  re_inner_nonneg x := by
    obtain ⟨a,p,h⟩ := Unitary.simple_square x
    have e : coeff x x = (a : ℂ) := smul_left_injective ℂ (id_nonzero S)
      ((restore x x).trans h)
    change 0 ≤ (coeff x x).re
    rwa [e,Complex.ofReal_re]
  add_left x y z := by simp only [coeff,dagger_add,Preadditive.comp_add,map_add]
  smul_left x y r := by
    change coeff (r • x) y = star r * coeff x y
    rw [coeff,dagger_smul,Linear.comp_smul,map_smul,smul_eq_mul]
    rfl
  definite x h := (comp_dagger_eq_zero_iff _).mp
    (by rw [← restore x x,show coeff x x = 0 from h,zero_smul])

theorem exists_channels (S X : C) [Simple S] :
    ∃ v : mult S X → (S ⟶ X),
      (∀ a b, v a ≫ dagger (v b) = if a = b then 𝟙 S else 0) ∧
      ∀ f : S ⟶ X, ∑ a, coeff (v a) f • v a = f := by
  let core := channelInner S X
  let : NormedAddCommGroup (S ⟶ X) := core.toNormedAddCommGroup
  let : InnerProductSpace ℂ (S ⟶ X) := InnerProductSpace.ofCore core.toCore
  let E := stdOrthonormalBasis ℂ (S ⟶ X)
  refine ⟨E,?_,?_⟩
  · intro a b
    have h : coeff (E b) (E a) = if b = a then 1 else 0 :=
      orthonormal_iff_ite.mp E.orthonormal b a
    rw [← restore,h]
    simp [ite_smul,eq_comm]
  intro f
  have e := E.sum_repr f
  simp_rw [OrthonormalBasis.repr_apply_apply] at e
  exact e

def vertex (S X : C) [Simple S] := (exists_channels S X).choose

theorem vertex_pair (a b : mult S X) :
    vertex S X a ≫ dagger (vertex S X b) = if a = b then 𝟙 S else 0 :=
  (exists_channels S X).choose_spec.1 _ _

theorem vertex_self (a : mult S X) : vertex S X a ≫ dagger (vertex S X a) = 𝟙 S := by
  rw [vertex_pair,ite_eq_left rfl]

theorem vertex_ne_zero (a : mult S X) : vertex S X a ≠ 0 := fun e =>
  id_nonzero S (by rw [← vertex_self a,e,zero_comp])

theorem vertex_expand (f : S ⟶ X) : ∑ a, coeff (vertex S X a) f • vertex S X a = f :=
  (exists_channels S X).choose_spec.2 f

theorem resolve (f : S ⟶ X) :
    ∑ a, f ≫ dagger (vertex S X a) ≫ vertex S X a = f := by
  refine Eq.trans ?_ (vertex_expand f)
  exact Finset.sum_congr rfl fun a _ => by rw [← assoc,← restore,Linear.smul_comp,id_comp]

theorem disjoint {i j : SimpleClass C} (n : i ≠ j) (f : i.rep ⟶ j.rep) : f = 0 := by
  by_contra h
  let := isIso_of_hom_simple h
  exact n (i.of_rep.symm.trans ((SimpleClass.of_eq_iff.mpr ⟨asIso f⟩).trans j.of_rep))

theorem total {I : Type*} [Fintype I] (R : I ≃ SimpleClass C) (X : C) :
    ∑ i, ∑ a, dagger (vertex (R i).rep X a) ≫ vertex (R i).rep X a = 𝟙 X := by
  apply Semisimple.map_ext_simple (𝟭 C) (IsMultifusionCategory.semisimple (k := ℂ) X)
  intro j f
  obtain ⟨j,rfl⟩ := R.surjective j
  change f ≫ _ = f ≫ 𝟙 X
  rw [comp_id,Preadditive.comp_sum,Fintype.sum_eq_single j,Preadditive.comp_sum,resolve]
  intro i n
  rw [Preadditive.comp_sum]
  exact Finset.sum_eq_zero fun a _ => by
    rw [← assoc,disjoint (R.injective.ne n.symm) (f ≫ dagger (vertex (R i).rep X a)),zero_comp]

end CatLib.LongoRehren

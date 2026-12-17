/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:28:37 +08:00
-/
module

public import CatLib.TensorCategory.Tannaka.Super
public import CatLib.HopfAlgebra.FiniteDualCoalgebra

/-! # Homogeneous vectors and covectors for a super fiber functor

Both the source and target parity of a matrix coefficient matter. The two
formulas below describe how their signs enter a change of tensor order.
-/

@[expose] public section
noncomputable section
namespace CatLib.Tannaka
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open FiniteDual
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

universe w u v
variable {k : Type w} [Field k] [NeZero (2 : k)] {V W : ModuleCat.{w} k}

/-- The homogeneous projector of parity `i`. -/
def slice (p : V ⟶ V) (i : Bool) : V ⟶ V :=
  if i then Parity.odd k p else Parity.even k p

theorem slice_sum (p : V ⟶ V) : slice p false + slice p true = 𝟙 V :=
  Parity.even_add_odd k p

theorem slice_twice {p : V ⟶ V} (hp : p ≫ p = 𝟙 V) (i j : Bool) :
    slice p i ≫ slice p j = if i = j then slice p i else 0 := by
  cases i <;> cases j <;>
    simp [slice, Parity.even_even k p hp, Parity.even_odd k p hp, Parity.odd_even k p hp,
      Parity.odd_odd k p hp]

theorem slice_parity (p : V ⟶ V) : slice p false - slice p true = p := by
  change Parity.even k p - Parity.odd k p = p
  rw [Parity.even, Parity.odd, ← smul_sub,
    show 𝟙 V + p - (𝟙 V - p) = p+p by abel, ← two_smul k, inv_smul_smul₀ (NeZero.ne _)]

theorem parity_slice {p : V ⟶ V} (hp : p ≫ p = 𝟙 V) (i : Bool) :
    p ≫ slice p i = if i then -slice p i else slice p i := by
  conv_lhs => lhs; rw [← slice_parity p]
  rw [Preadditive.sub_comp, slice_twice hp, slice_twice hp]
  cases i <;> simp

theorem slice_sign {p : V ⟶ V} {q : W ⟶ W} (hp : p ≫ p = 𝟙 V) (hq : q ≫ q = 𝟙 W)
    (i j : Bool) :
    (slice p i ⊗ₘ slice q j) ≫ Parity.sign k p q =
      if i && j then -(slice p i ⊗ₘ slice q j) else (slice p i ⊗ₘ slice q j) := by
  have h : slice q j ≫ q = if j then -slice q j else slice q j := by
    conv_lhs => rhs; rw [← slice_parity q]
    rw [Preadditive.comp_sub, slice_twice hq, slice_twice hq]
    cases j <;> simp
  rw [Parity.sign, Preadditive.comp_add, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
    Category.comp_id, h, show Parity.even k p = slice p false from rfl,
    show Parity.odd k p = slice p true from rfl, slice_twice hp, slice_twice hp]
  cases i <;> cases j <;> simp
  rw [eq_neg_iff_add_eq_zero, ← MonoidalPreadditive.tensor_add, neg_add_cancel,
    MonoidalPreadditive.tensor_zero]

theorem sign_slice {p : V ⟶ V} {q : W ⟶ W} (hp : p ≫ p = 𝟙 V) (hq : q ≫ q = 𝟙 W)
    (i j : Bool) :
    Parity.sign k p q ≫ (slice p i ⊗ₘ slice q j) =
      if i && j then -(slice p i ⊗ₘ slice q j) else (slice p i ⊗ₘ slice q j) := by
  rw [Parity.sign, Preadditive.add_comp, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
    Category.id_comp, parity_slice hq, show Parity.even k p = slice p false from rfl,
    show Parity.odd k p = slice p true from rfl, slice_twice hp, slice_twice hp]
  cases i <;> cases j <;> simp
  rw [eq_neg_iff_add_eq_zero, ← MonoidalPreadditive.tensor_add, neg_add_cancel,
    MonoidalPreadditive.tensor_zero]

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] {F : C ⥤ ModuleCat.{w} k} [F.Monoidal] {z : TensorAut F}
  {X Y : C}

/-- Project a vector to the specified parity. -/
def part (z : TensorAut F) (X : C) (i : Bool) := slice (z.asIso.hom.hom.app X) i

/-- Evaluate a pair of covectors on a monoidal functor's tensor product. -/
def copair (φ : Module.Dual k (F.obj X)) (ψ : Module.Dual k (F.obj Y)) :
    Module.Dual k (F.obj (X ⊗ Y)) := (pair φ ψ).comp (δ F X Y).hom

omit [NeZero (2 : k)] in
theorem pair_flip (φ : Module.Dual k V) (ψ : Module.Dual k W)
    (u : V ⊗[k] W) : pair ψ φ ((β_ V W).hom.hom u) = pair φ ψ u := by
  induction u using TensorProduct.inductionOn with
  | tmul x y => exact mul_comm (ψ y) (φ x)
  | add u v hu hv => simp only [map_add, hu, hv]

omit [NeZero (2 : k)] in
theorem pair_comp (φ : Module.Dual k V) (ψ : Module.Dual k W)
    (f : V ⟶ V) (g : W ⟶ W) (u : V ⊗[k] W) :
    pair (φ.comp f.hom) (ψ.comp g.hom) u = pair φ ψ ((f ⊗ₘ g).hom u) := by
  induction u using TensorProduct.inductionOn with
  | tmul x y => rfl
  | add u v hu hv => simp only [map_add, hu, hv]

namespace IsSuperFiberFunctor
variable (h : IsSuperFiberFunctor F z)
include h

theorem cross_vectors (x : F.obj X) (y : F.obj Y) (i j : Bool) :
    (F.map (β_ X Y).hom).hom ((μ F X Y).hom
      ((part z X i).hom x ⊗ₜ[k] (part z Y j).hom y)) =
    if i && j then -(μ F Y X).hom ((part z Y j).hom y ⊗ₜ[k] (part z X i).hom x)
    else (μ F Y X).hom ((part z Y j).hom y ⊗ₜ[k] (part z X i).hom x) := by
  have eq := h.braided X Y
  have e := congrArg ((part z X i ⊗ₘ part z Y j) ≫ ·) eq
  unfold part at e
  rw [← Category.assoc, ← Category.assoc, ← Category.assoc,
    slice_sign (h.square_app X) (h.square_app Y)] at e
  split <;> rename_i hij
  · rw [ite_eq_left hij, Preadditive.neg_comp, Preadditive.neg_comp] at e
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom e) (x ⊗ₜ[k] y)
  · rw [ite_eq_right hij] at e
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom e) (x ⊗ₜ[k] y)

theorem cross_covectors (φ : Module.Dual k (F.obj X)) (ψ : Module.Dual k (F.obj Y))
    (i j : Bool) :
    (copair (F := F) (ψ.comp (part z Y j).hom) (φ.comp (part z X i).hom)).comp
      (F.map (β_ X Y).hom).hom =
      if i && j then -copair (F := F) (φ.comp (part z X i).hom) (ψ.comp (part z Y j).hom)
      else copair (F := F) (φ.comp (part z X i).hom) (ψ.comp (part z Y j).hom) := by
  let p := z.asIso.hom.hom.app X
  let q := z.asIso.hom.hom.app Y
  have eq : F.map (β_ X Y).hom ≫ δ F Y X =
      δ F X Y ≫ Parity.sign k p q ≫ (β_ (F.obj X) (F.obj Y)).hom := by
    apply (cancel_epi (μ F X Y)).mp
    rw [← Category.assoc, h.braided, Category.assoc, Functor.Monoidal.μ_δ,
      Category.comp_id, Functor.Monoidal.μ_δ_assoc]
  ext w
  change pair _ _ ((F.map (β_ X Y).hom ≫ δ F Y X).hom w) = _
  rw [eq, ModuleCat.comp_apply, ModuleCat.comp_apply, pair_flip, pair_comp,
    ← ModuleCat.comp_apply, part, part, sign_slice (h.square_app X) (h.square_app Y)]
  split <;> simp only [copair, LinearMap.neg_apply, LinearMap.comp_apply,
    pair_comp, ModuleCat.hom_neg, map_neg] <;> rfl

end IsSuperFiberFunctor
end CatLib.Tannaka

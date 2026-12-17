/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:58:29 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.MonoidalTensorProduct
public import CatLib.TensorCategory.FiberFunctor
public import CatLib.TensorCategory.TensorStructure
public import Mathlib.Algebra.Category.ModuleCat.Free
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.CategoryTheory.Abelian.ShortExact
public import Mathlib.CategoryTheory.Linear.Yoneda
public import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # A tensor comparison for the regular projective (EGNO 6.1.14)

A single map ξ : P ⟶ P ⊗ P gives a natural comparison on the linear
coyoneda functor of P. To show it is invertible it suffices to take
simples in both variables, by exactness and induction on composition
series. This argument does not require constructing a Deligne product.
-/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory Limits MonoidalCategory Opposite
open scoped TensorProduct
universe u w
set_option backward.isDefEq.respectTransparency false

section Exact

variable {C : Type*} [Category* C] [Abelian C] {D : Type*} [Category* D] [Abelian D]

/-- A natural transformation between two exact functors on a length category
is invertible as soon as it is invertible on representatives of the simples. -/
theorem isIso_app_of_simple {F G : C ⥤ D} [F.Additive] [G.Additive]
    (τ : F ⟶ G) (hF : ∀ S : ShortComplex C, S.ShortExact → (S.map F).ShortExact)
    (hG : ∀ S : ShortComplex C, S.ShortExact → (S.map G).ShortExact)
    (hs : ∀ i : SimpleClass C, IsIso (τ.app i.rep)) {X : C} (finite : HasFiniteLength X) :
    IsIso (τ.app X) := by
  obtain ⟨series⟩ := finite
  induction series with
  | zero z => exact (F.map_isZero z).isIso (G.map_isZero z) _
  | snoc S h simple _ ih =>
    have iso := (τ.isIso_app_iff_of_iso (SimpleClass.repOfIso S.X₃)).mp (hs _)
    exact ShortComplex.isIso₂_of_shortExact_of_isIso₁₃' (S.mapNatTrans τ)
      (hF S h) (hG S h) ih iso

end Exact

section Comparison

variable {k : Type w} [Field k] {C : Type*} [Category* C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MultiringCategory k C]
  {F : C ⥤ ModuleCat.{w} k} (hF : IsFiberFunctorBase k F)
  (τ : F.prod F ⋙ tensor (ModuleCat k) ⟶ tensor C ⋙ F)

include hF in
/-- A comparison between the tensor bifunctors of an exact functor to vector
spaces is invertible if it is invertible on all pairs of simple representatives. -/
theorem IsFiberFunctorBase.isIso_tensorComparison
    (hs : ∀ i j : SimpleClass C, IsIso (τ.app (i.rep, j.rep))) : IsIso τ := by
  let := hF.preservesFiniteLimits
  let := hF.preservesFiniteColimits
  let := F.additive_of_preserves_binary_products
  have left (X : C) (hx : ∀ j : SimpleClass C, IsIso (τ.app (X, j.rep))) (Y : C) :
      IsIso (τ.app (X, Y)) := by
    let t : F ⋙ tensorLeft (F.obj X) ⟶ tensorLeft X ⋙ F := {
      app Z := τ.app (X, Z)
      naturality := fun {Y Z} f => by
        have h := τ.naturality (Prod.mkHom (𝟙 X) f)
        change (F.map (𝟙 X) ⊗ₘ F.map f) ≫ τ.app (X, Z) =
          τ.app (X, Y) ≫ F.map (𝟙 X ⊗ₘ f) at h
        rw [F.map_id, id_tensorHom, id_tensorHom] at h
        exact h }
    exact isIso_app_of_simple t
      (fun S h => ((h.map_of_exact F).splittingOfProjective.map (tensorLeft (F.obj X))).shortExact)
      (fun S h => (MultiringCategory.exact_left (k := k) X S h).map_of_exact F)
      hx (LocallyFinite.finite_length (k := k) Y)
  refine (NatTrans.isIso_iff_isIso_app τ).mpr (fun ⟨X, Y⟩ => ?_)
  let t : F ⋙ tensorRight (F.obj Y) ⟶ tensorRight Y ⋙ F := {
    app Z := τ.app (Z, Y)
    naturality := fun {X Z} f => by
      have h := τ.naturality (Prod.mkHom f (𝟙 Y))
      change (F.map f ⊗ₘ F.map (𝟙 Y)) ≫ τ.app (Z, Y) =
        τ.app (X, Y) ≫ F.map (f ⊗ₘ 𝟙 Y) at h
      rw [F.map_id, tensorHom_id, tensorHom_id] at h
      exact h }
  exact isIso_app_of_simple t
    (fun S h => ((h.map_of_exact F).splittingOfProjective.map (tensorRight (F.obj Y))).shortExact)
    (fun S h => (MultiringCategory.exact_right (k := k) Y S h).map_of_exact F)
    (fun i => left i.rep (hs i) Y) (LocallyFinite.finite_length (k := k) X)

end Comparison

variable (k : Type w) [Field k] {C : Type u} [Category.{w} C] [Abelian C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MultiringCategory k C] (P : C)

/-- The natural comparison determined by a single map from P to its tensor square. -/
def integralTensorComparison (ξ : P ⟶ P ⊗ P) :
    ((linearCoyoneda k C).obj (op P)).prod ((linearCoyoneda k C).obj (op P)) ⋙
      tensor (ModuleCat k) ⟶ tensor C ⋙ (linearCoyoneda k C).obj (op P) where
  app p := ModuleCat.ofHom ((Linear.leftComp k _ ξ).comp
    (TensorProduct.lift (tensorHomLinear₂ k P p.1 P p.2)))
  naturality := by
    intro X Y f
    refine ModuleCat.hom_ext (TensorProduct.ext' fun (a : P ⟶ X.1) (b : P ⟶ X.2) => ?_)
    change ξ ≫ ((a ≫ f.1) ⊗ₘ (b ≫ f.2)) = (ξ ≫ (a ⊗ₘ b)) ≫ (f.1 ⊗ₘ f.2)
    rw [Category.assoc, tensorHom_comp_tensorHom]

theorem integralTensorComparison_apply (ξ : P ⟶ P ⊗ P) {X Y : C} (f : P ⟶ X) (g : P ⟶ Y) :
    ((integralTensorComparison k P ξ).app (X, Y)).hom (f ⊗ₜ[k] g) = ξ ≫ (f ⊗ₘ g) := rfl

variable (hF : IsFiberFunctorBase k ((linearCoyoneda k C).obj (op P))) (ξ : P ⟶ P ⊗ P) (d : SimpleClass C → ℕ)
    (b : ∀ i : SimpleClass C, Module.Basis (Fin (d i)) k (P ⟶ i.rep))
    (c : ∀ i j : SimpleClass C,
      Module.Basis (Fin (d i) × Fin (d j)) k (P ⟶ i.rep ⊗ j.rep))
    (h : ∀ i j m n, ξ ≫ (b i m ⊗ₘ b j n) = c i j (m, n))

/-- When the prescribed simple-pair bases agree, the comparison is a natural isomorphism. -/
def integralTensorIso : ((linearCoyoneda k C).obj (op P)).prod ((linearCoyoneda k C).obj (op P)) ⋙
      tensor (ModuleCat k) ≅ tensor C ⋙ (linearCoyoneda k C).obj (op P) := by
  let t := integralTensorComparison k P ξ
  have : IsIso t := by
    apply hF.isIso_tensorComparison t
    intro i j
    let B := (b i).tensorProduct (b j)
    let e := B.equiv (c i j) (Equiv.refl _)
    have eq : t.app (i.rep, j.rep) = e.toModuleIso.hom := by
      refine ModuleCat.hom_ext (B.ext fun ⟨m, n⟩ => ?_)
      change (t.app (i.rep, j.rep)).hom (B (m, n)) = B.equiv (c i j) (Equiv.refl _) (B (m, n))
      rw [Module.Basis.equiv_apply]
      unfold B
      rw [Module.Basis.tensorProduct_apply]
      exact h i j m n
    rw [eq]
    infer_instance
  exact asIso t

theorem integralTensorIso_apply {X Y : C} (f : P ⟶ X) (g : P ⟶ Y) :
    ((integralTensorIso k P hF ξ d b c h).hom.app (X, Y)).hom (f ⊗ₜ[k] g) =
      ξ ≫ (f ⊗ₘ g) := rfl

end CatLib

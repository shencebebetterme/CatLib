/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 11:34:55 +08:00
-/
module

public import CatLib.FusionCategory.ExactFactorization
public import CatLib.TensorCategory.Pivotal.PairingNorm
public import CatLib.TensorCategory.Pivotal.Restriction

/-! # Intrinsic dimension of an exact factorization -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalPreadditive
open Category Limits
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

open FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [CategoryTheory.Category.{_} C]
    [FusionCategory k C] [Fintype (SimpleClass C)] {S T : ClosedSimpleClasses k C}

/-- Intrinsic dimension is multiplicative for exact factorizations, with
no commutation condition on the factors. -/
theorem ClosedSimpleClasses.ExactFactorization.categoricalDim_mul
    (h : S.ExactFactorization T) (p : PivotalStructure C)
    (s : ∀ i : SimpleClass S.Category, i.rep ≅ (doubleDual S.Category).obj i.rep)
    (t : ∀ j : SimpleClass T.Category, j.rep ≅ (doubleDual T.Category).obj j.rep)
    (w : ∀ l : SimpleClass C, l.rep ≅ (doubleDual C).obj l.rep) :
    categoricalDimOfIso k w = categoricalDimOfIso k s * categoricalDimOfIso k t := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := S.Category)
  let := FiniteAbelianCategory.finite_simples (k := k) (C := T.Category)
  let := Fintype.ofFinite (SimpleClass S.Category)
  let := Fintype.ofFinite (SimpleClass T.Category)
  let e := (S.simpleEquiv.prodCongr T.simpleEquiv).trans h.labelEquiv
  unfold categoricalDimOfIso
  trans ∑ i : SimpleClass C, squaredNormOfIso k (w i)
  · exact Finset.sum_congr (by ext; simp) fun _ _ => rfl
  rw [← Equiv.sum_comp e,Fintype.sum_prod_type,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  let a : (e (i,j)).rep ≅ i.rep.obj ⊗ j.rep.obj :=
    h.repIso (S.simpleEquiv i,T.simpleEquiv j) ≪≫
      tensorIso (S.underlyingRepIso i) (T.underlyingRepIso j)
  let := S.simple_underlying i.rep
  let := T.simple_underlying j.rep
  let : Simple (S.property.ι.obj i.rep) := S.simple_underlying i.rep
  let : Simple (T.property.ι.obj j.rep) := T.simple_underlying j.rep
  let f := p.iso.app i.rep.obj
  let g := p.iso.app j.rep.obj
  exact (squaredNormOfIso_tensor k a f g (w _)).trans
    (congrArg₂ (· * ·) (squaredNormOfIso_map k S.property.ι (s i) f)
      (squaredNormOfIso_map k T.property.ι (t j) g))

end CatLib

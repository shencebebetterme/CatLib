/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 10:11:05 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.KrullSchmidt
public import CatLib.CategoryTheory.Abelian.IndecomposableDecomposition
public import Mathlib.CategoryTheory.IsomorphismClasses

/-! # Cancellation of equal numbers of copies of finite-length objects

Krull–Schmidt identifies the fibers over each isomorphism class. Their
cardinalities can be divided by the common positive number of copies.
-/

@[expose] public section
namespace CatLib
open CategoryTheory Limits
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts

namespace KrullSchmidt

private def fiberCopies {I T : Type*} (D : Type) (f : I → T) (t : T) :
    {p : Σ _ : D, I // f p.2 = t} ≃ D × {i // f i = t} where
  toFun p := ⟨p.val.1,p.val.2,p.property⟩
  invFun x := ⟨⟨x.1,x.2.val⟩,x.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem cancel_index {I J D : Type} [Fintype I] [Fintype J] [Fintype D] [Nonempty D]
    {T : Type*} (f : I → T) (g : J → T) (e : (Σ _ : D, I) ≃ (Σ _ : D, J))
    (h : ∀ p, f p.2 = g (e p).2) : ∃ s : I ≃ J, ∀ i, f i = g (s i) := by
  have eq (t : T) : Fintype.card {i // f i = t} = Fintype.card {j // g j = t} := by
    let a := (fiberCopies D f t).symm.trans ((e.subtypeEquiv
      (p := fun p => f p.2 = t) (q := fun p => g p.2 = t) (fun p => by rw [h p])).trans
      (fiberCopies D g t))
    have b := Fintype.card_congr a
    rw [Fintype.card_prod,Fintype.card_prod] at b
    exact Nat.eq_of_mul_eq_mul_left Fintype.card_pos b
  let r := fun t => Fintype.equivOfCardEq (eq t)
  exact ⟨Equiv.ofFiberEquiv r, fun i => (Equiv.ofFiberEquiv_map r i).symm⟩

end KrullSchmidt

variable {C : Type*} [Category* C] [Abelian C] {X Y : C}

theorem HasFiniteLength.cancel_copies (hX : HasFiniteLength X) (hY : HasFiniteLength Y)
    {D : Type} [Fintype D] [Nonempty D]
    (e : (⨁ fun _ : D => X) ≅ ⨁ fun _ : D => Y) : Nonempty (X ≅ Y) := by
  obtain ⟨m,V,hV,⟨v⟩⟩ := hX.exists_indecomposable_decomposition
  obtain ⟨n,W,hW,⟨w⟩⟩ := hY.exists_indecomposable_decomposition
  let a := biproduct.mapIso (fun _ : D => v) ≪≫
    biproductBiproductIso (fun _ : D => Fin m) (fun _ => V)
  let b := biproduct.mapIso (fun _ : D => w) ≪≫
    biproductBiproductIso (fun _ : D => Fin n) (fun _ => W)
  obtain ⟨σ,hσ⟩ := KrullSchmidt.uniqueness (a.symm ≪≫ e ≪≫ b) (fun p => hV p.2)
    (fun p => hW p.2) (fun p => (hX.of_mono (biproduct.ι V p.2 ≫ v.inv)).isLocalRing_end (hV p.2))
  let cl := Quotient.mk (isIsomorphicSetoid C)
  obtain ⟨s,hs⟩ := KrullSchmidt.cancel_index (cl ∘ V) (cl ∘ W) σ
    (fun p => Quotient.sound (hσ p))
  have iso (i : Fin m) : Nonempty (W (s i) ≅ V i) := Quotient.exact (hs i).symm
  exact ⟨v ≪≫ biproduct.whiskerEquiv s (fun i => (iso i).some) ≪≫ w.symm⟩

end CatLib

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:43:36 +08:00
-/
module

public import CatLib.CategoryTheory.ReducedProduct.Functor
public import CatLib.CategoryTheory.Monoidal.SuperFrame
public import Mathlib.Order.Filter.Ultrafilter.Basic

/-! # Simultaneous homogeneous frames

Uniform boundedness of the number of line summands leaves only
finitely many possible parity profiles. An ultrafilter therefore
selects a single profile for each object. The individual inclusions
and projections need only be specified on the corresponding large set.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false
universe v u w
namespace ReducedProduct
open Filter OddLine

variable {ι : Type w} {U : Filter ι} {C : ι → Type u} [∀ i, Category.{v} (C i)]
    {X Y Z : ReducedProduct U C}
    [∀ i, MonoidalCategory (C i)]

/-- A fixed parity line in the reduced product is the family of the
corresponding parity lines. -/
def lineIso (L : ReducedProduct U C) (b : Bool) :
    line L b ≅ ⟨fun i => line (L.obj i) b⟩ := by
  cases b <;> exact Iso.refl _

variable [∀ i, Preadditive (C i)]

/-- The family of odd lines supplies the odd line in the reduced product. -/
def oddLine [∀ i, SymmetricCategory (C i)] (L : ReducedProduct U C)
    (u : ∀ i, OddLine (L.obj i)) : OddLine L where
  square := iso fun i => (u i).square
  sign := DepGerm.congr fun i => (u i).sign

variable [∀ i, HasFiniteBiproducts (C i)] {L : ReducedProduct U C}

/-- Obtain a frame when the parity profile has already been fixed. -/
theorem frame_of_profile {m : ℕ} (p : Fin m → Bool)
    (h : ∀ᶠ i in U, Nonempty (X.obj i ≅ ⨁ fun j => line (L.obj i) (p j))) :
    Nonempty (SuperFrame L X) := by
  classical
  let good (i : ι) := Nonempty (X.obj i ≅ ⨁ fun j => line (L.obj i) (p j))
  let M (j : Fin m) : ReducedProduct U C := ⟨fun i => line (L.obj i) (p j)⟩
  let e (j : Fin m) : line L (p j) ≅ M j := lineIso L (p j)
  let a (j : Fin m) (i : ι) : (M j).obj i ⟶ X.obj i :=
    if q : good i then (SuperFrame.ofIso p q.some).i j else 0
  let b (j : Fin m) (i : ι) : X.obj i ⟶ (M j).obj i :=
    if q : good i then (SuperFrame.ofIso p q.some).p j else 0
  let ι' (j : Fin m) : M j ⟶ X := hom (a j)
  let π (j : Fin m) : X ⟶ M j := hom (b j)
  have comp (j : Fin m) : ι' j ≫ π j = 𝟙 _ := by
    apply DepGerm.mk_eq.mpr
    exact h.mono fun i q => show a j i ≫ b j i = 𝟙 _ from by
      simp only [a,b,show good i from q,dite_true]
      exact (SuperFrame.ofIso p q.some).retract j
  have orth (j l : Fin m) (ne : j ≠ l) : ι' j ≫ π l = 0 := by
    apply DepGerm.mk_eq.mpr
    exact h.mono fun i q => show a j i ≫ b l i = 0 from by
      simp only [a,b,show good i from q,dite_true]
      exact (SuperFrame.ofIso p q.some).orth j l ne
  have total : ∑ j, π j ≫ ι' j = 𝟙 X := by
    change ∑ j, hom (X := X) (Y := X) (fun i => b j i ≫ a j i) = 𝟙 X
    rw [sum_hom]
    apply DepGerm.mk_eq.mpr
    exact h.mono fun i q => show ∑ j, b j i ≫ a j i = 𝟙 _ from by
      simp only [a,b,show good i from q,dite_true]
      exact (SuperFrame.ofIso p q.some).total
  refine ⟨{ ι := Fin m
            degree := p
            i := fun j => (e j).hom ≫ ι' j
            p := fun j => π j ≫ (e j).inv
            retract := fun j => ?_
            orth := fun j l ne => ?_
            total := ?_ }⟩
  · rw [Category.assoc,← Category.assoc (ι' j), comp,Category.id_comp,Iso.hom_inv_id]
  · rw [Category.assoc,← Category.assoc (ι' j), orth j l ne,zero_comp,comp_zero]
  · simpa only [Category.assoc,Iso.inv_hom_id_assoc] using total

/-- A uniform rank bound suffices to trivialize the family over an ultrafilter. -/
theorem frame {V : Ultrafilter ι} {L X : ReducedProduct V.toFilter C} {d : ℕ}
    (h : ∀ᶠ i in V, ∃ (m : ℕ) (p : Fin m → Bool), m < d ∧
      Nonempty (X.obj i ≅ ⨁ fun j => line (L.obj i) (p j))) :
    Nonempty (SuperFrame L X) := by
  let P := Σ m : Fin d, Fin m.val → Bool
  have bounded : ∀ᶠ i in V, ∃ p : P,
      Nonempty (X.obj i ≅ ⨁ fun j => line (L.obj i) (p.snd j)) := by
    apply h.mono
    rintro i ⟨m,p,lt,e⟩
    exact ⟨⟨⟨m,lt⟩,p⟩,e⟩
  obtain ⟨p,hp⟩ := Ultrafilter.eventually_exists_iff.mp bounded
  exact frame_of_profile p.snd hp

end ReducedProduct
end CatLib

/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:51:55 +08:00
-/
module

public import CatLib.Classification.Invariant
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.SetTheory.Cardinal.Finite

/-! # Counting equivalence classes by the size of each orbit

An entry in the multiset occurs once per orbit, with value the number of
elements in that orbit. A decomposition gives an actual numbering of all
elements and a criterion for two of them to belong to the same orbit.
-/

@[expose] public section
noncomputable section
namespace CatLib

/-- Finite orbit decomposition, allowing the set of objects to live in a
larger universe than the indices. -/
def OrbitSizes {X : Type*} (r : X → X → Prop) (s : Multiset ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (w : I → ℕ) (e : X ≃ Σ i, Fin (w i)),
    (∀ i, 0 < w i) ∧ (∀ x y, r x y ↔ (e x).1 = (e y).1) ∧
    (∑ i, ({w i} : Multiset ℕ)) = s

namespace OrbitSizes
variable {X Y : Type*} {r : X → X → Prop} {t : Y → Y → Prop} {s : Multiset ℕ}

theorem congr (e : X ≃ Y) (hr : ∀ x y, r x y ↔ t (e x) (e y)) (h : OrbitSizes t s) :
    OrbitSizes r s := by
  obtain ⟨I,f,w,p,a,b,c⟩ := h
  exact ⟨I,f,w,e.trans p,a,fun x y => (hr x y).trans (b _ _),c⟩

theorem of_key [Finite X] {I : Type} [Fintype I] (f : X → I)
    (surj : Function.Surjective f) (h : ∀ x y, r x y ↔ f x = f y) :
    OrbitSizes r (∑ i : I, ({Nat.card {x // f x = i}} : Multiset ℕ)) := by
  classical
  let := Fintype.ofFinite X
  let p (i : I) := Fintype.equivFinOfCardEq
    (Nat.card_eq_fintype_card (α := {x // f x = i})).symm
  refine ⟨I,inferInstance,fun i => Nat.card {x // f x = i},
    (Equiv.sigmaFiberEquiv f).symm.trans (Equiv.sigmaCongrRight p),?_,h,rfl⟩
  intro i
  obtain ⟨x,hx⟩ := surj i
  let : Nonempty {x // f x = i} := ⟨⟨x,hx⟩⟩
  exact Nat.card_pos

theorem single (all : ∀ x y, r x y) {n : ℕ} (card : Nat.card X = n) (pos : 0 < n) :
    OrbitSizes r {n} := by
  have hn := card.trans_ne pos.ne'
  let := Nat.finite_of_card_ne_zero hn
  let := Fintype.ofFinite X
  let e := Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card.symm.trans card)
  let g : X ≃ Σ _ : Unit, Fin n :=
    { toFun := fun x => ⟨(),e x⟩, invFun := fun y => e.symm y.2
      left_inv := fun x => e.symm_apply_apply x
      right_inv := fun y => by simp }
  exact ⟨Unit,inferInstance,fun _ => n,g,fun _ => pos,
    fun x y => iff_of_true (all _ _) rfl,by rw [Fintype.sum_unique]⟩

theorem sigma {I : Type} [Fintype I] {A : I → Type*} {w : I → Multiset ℕ}
    (r : Sigma A → Sigma A → Prop)
    (sep : ∀ x y, r x y → x.1 = y.1)
    (h : ∀ i, OrbitSizes (fun x y => r ⟨i,x⟩ ⟨i,y⟩) (w i)) :
    OrbitSizes r (∑ i, w i) := by
  classical
  unfold OrbitSizes at h
  choose J f n e a b c using h
  let : ∀ i, Fintype (J i) := f
  let p := (Equiv.sigmaCongrRight e).trans (Equiv.sigmaAssoc (fun i j => Fin (n i j))).symm
  refine ⟨Σ i,J i,inferInstance,fun x => n x.1 x.2,p,fun x => a _ _,?_,?_⟩
  · rintro ⟨i,x⟩ ⟨j,y⟩
    change r ⟨i,x⟩ ⟨j,y⟩ ↔ (⟨i,(e i x).1⟩ : Sigma J) = ⟨j,(e j y).1⟩
    constructor
    · intro z
      obtain rfl : i = j := sep _ _ z
      exact congrArg (Sigma.mk i) ((b i x y).mp z)
    · intro z
      obtain rfl : i = j := congrArg Sigma.fst z
      exact (b i x y).mpr (eq_of_heq (Sigma.mk.inj z).2)
  · rw [Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun i _ => c i

theorem equivalence (h : OrbitSizes r s) : Equivalence r := by
  obtain ⟨_,_,_,e,_,b,_⟩ := h
  exact ⟨fun x => (b _ _).mpr rfl,fun a => (b _ _).mpr ((b _ _).mp a).symm,
    fun a d => (b _ _).mpr (((b _ _).mp a).trans ((b _ _).mp d))⟩

/-- Counting the orbits counts the entries in their size multiset. -/
theorem card_quotient (h : OrbitSizes r s) :
    Nat.card (Quotient (⟨r,h.equivalence⟩ : Setoid X)) = s.card := by
  obtain ⟨I,f,w,e,a,b,rfl⟩ := h
  let p (x : X) := (e x).1
  have surj : Function.Surjective p := fun i =>
    ⟨e.symm ⟨i,⟨0,a i⟩⟩,congrArg Sigma.fst (e.apply_symm_apply _)⟩
  let q : Quotient (Setoid.ker p) ≃ I := Setoid.quotientKerEquivOfSurjective p surj
  refine (Nat.card_congr ((Quotient.congr (Equiv.refl _) (fun x y => b x y)).trans q)).trans ?_
  simp [Multiset.card_sum,Nat.card_eq_fintype_card]

end OrbitSizes
end CatLib

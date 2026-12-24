/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 16:31:50 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.PointwiseReassociation
public import CatLib.CategoryTheory.Monoidal.StringDiagram.MacLaneCoherence

/-! # Coherence for natural transformations of iterates

The variables are the evaluation functors from a finite power of the
original category. A generated arrow is a natural isomorphism. Testing
arity four recovers the pentagon, arity three the hexagon and arity two
the involution and triangle.
-/

@[expose] public section
noncomputable section
namespace CatLib.MacLane
open CategoryTheory TensorReassociation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C : Type*} [Category* C] {A : TensorReassociation C} {n : ℕ}

/-- Equality of the generated natural transformations between iterates
of the tensor product of arity `n`. -/
def Iterates (R : (A.onFunctors (Fin n → C)).Calculus) : Prop :=
  CoherentAt R (CategoryTheory.Pi.eval (fun _ : Fin n => C))

private theorem pent {R : (A.onFunctors (Fin 4 → C)).Calculus} (h : Iterates R) :
    ∀ Z, A.PentagonAt Z := by
  intro Z W X Y
  let c (j : Fin 4) : C := match j.val with | 0 => W | 1 => X | 2 => Y | _ => Z
  exact NatTrans.congr_app (CoherentAt.pentagon (R := R) (c := CategoryTheory.Pi.eval _) h) c

private theorem involutive {R : (A.onFunctors (Fin 2 → C)).Calculus} (h : Iterates R)
    (s : A.Commutor) (hs : R.commutes (s.onFunctors _)) : s.Involutive := by
  intro X Y
  let c (j : Fin 2) : C := match j.val with | 0 => X | _ => Y
  exact NatTrans.congr_app
    (CoherentAt.involutive (R := R) (c := CategoryTheory.Pi.eval _) h _ hs) c

private theorem hexagon {R : (A.onFunctors (Fin 3 → C)).Calculus} (h : Iterates R)
    (s : A.Commutor) (hs : R.commutes (s.onFunctors _)) : s.Hexagon := by
  intro X Y Z
  let c (j : Fin 3) : C := match j.val with | 0 => X | 1 => Y | _ => Z
  exact NatTrans.congr_app
    (CoherentAt.hexagon (R := R) (c := CategoryTheory.Pi.eval _) h _ hs) c

variable (i : ∀ X Y Z, IsIso (A.α X Y Z)) (s : A.Commutor)
  {K : C} (L : A.tensorLeft K ≅ 𝟭 C)

/-- Theorem 3.1 in the functor category, without a chosen unit. -/
theorem associative_iterates_iff :
    (∀ n, Iterates (n := n) (associative (iso_onFunctors _ i))) ↔
      ∀ Z, A.PentagonAt Z := by
  refine ⟨fun h => pent (h 4), ?_⟩
  intro h n X Y x y f g
  exact associative_coherence _ (pentagon_onFunctors _ h) _

/-- Theorem 4.2 in the functor category, without a chosen unit. -/
theorem commutative_iterates_iff :
    (∀ n, Iterates (n := n) (commutative (iso_onFunctors _ i) (s.onFunctors _))) ↔
      (∀ Z, A.PentagonAt Z) ∧ s.Involutive ∧ s.Hexagon := by
  refine ⟨fun h => ⟨pent (h 4), involutive (h 2) s rfl, hexagon (h 3) s rfl⟩, ?_⟩
  rintro ⟨hp, hi, hh⟩ n X Y x y f g
  exact commutative_coherence _ (pentagon_onFunctors _ hp) _ (hi.onFunctors _) (hh.onFunctors _) _

/-- Theorem 5.1 in the functor category, with constant factors allowed. -/
theorem unital_iterates_iff :
    (∀ n, Iterates (n := n)
      (unital (iso_onFunctors _ i) (s.onFunctors _) (identityOnFunctors _ L))) ↔
      (∀ Z, A.PentagonAt Z) ∧ s.Involutive ∧ s.Hexagon ∧ s.UnitEquations L ∧ s.Triangle L := by
  constructor
  · intro h
    have hp := pent (h 4)
    have : A.Coherent := ⟨i, hp⟩
    have ht : s.Triangle L := by
      intro X Y
      let c (j : Fin 2) : C := match j.val with | 0 => X | _ => Y
      let E := Fin 2 → C
      let R := unital (iso_onFunctors E i) (s.onFunctors E) (identityOnFunctors E L)
      exact NatTrans.congr_app (CoherentAt.triangle (R := R) (c := CategoryTheory.Pi.eval _)
        (h 2) (s.onFunctors E) rfl ((Functor.const E).obj K) rfl) c
    exact ⟨hp, involutive (h 2) s rfl, hexagon (h 3) s rfl, s.unitEquations L ht, ht⟩
  · rintro ⟨hp, hi, hh, _, ht⟩ n X Y x y f g
    exact unital_coherence _ (pentagon_onFunctors _ hp) _ (hi.onFunctors _) (hh.onFunctors _)
      _ (ht.onFunctors _ L) _

end CatLib.MacLane

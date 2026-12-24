/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 16:22:14 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.StringDiagram.MacLanePaths

/-! # Mac Lane's coherence diagrams are necessary

Each equation is a comparison of two explicit composites on the same
bracketed variables. Equal values of distinct variables are allowed.
-/

@[expose] public section
noncomputable section
namespace CatLib.MacLane
open CategoryTheory TensorReassociation
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] {A : TensorReassociation C} {R : A.Calculus}

/-- Compare the paths of lengths three and two on four variables. -/
theorem CoherentAt.pentagon {c : Fin 4 → C} (h : CoherentAt R c) :
    A.right (A.α (c 0) (c 1) (c 2)) (c 3) ≫ A.α (c 0) (A.tensor (c 1) (c 2)) (c 3) ≫
      A.left (c 0) (A.α (c 1) (c 2) (c 3)) =
    A.α (A.tensor (c 0) (c 1)) (c 2) (c 3) ≫ A.α (c 0) (c 1) (A.tensor (c 2) (c 3)) := by
  let w : Term R c (c 0) := .var 0
  let x : Term R c (c 1) := .var 1
  let y : Term R c (c 2) := .var 2
  let z : Term R c (c 3) := .var 3
  have a := ((Generated.assoc w x y).pair (.refl z)).trans
    ((Generated.assoc w (x.pair y) z).trans ((Generated.refl w).pair (.assoc x y z)))
  have b := (Generated.assoc (w.pair x) y z).trans (.assoc w x (y.pair z))
  exact h (by change ([0, 1, 2, 3] : List (Fin 4)).Nodup; decide) a b

theorem Coherent.pentagon (h : Coherent R) : ∀ Z, A.PentagonAt Z := by
  intro Z W X Y
  let c (j : Fin 4) : C := match j.val with | 0 => W | 1 => X | 2 => Y | _ => Z
  exact CoherentAt.pentagon (c := c) (R := R) (@h _ c)

/-- Compare a double crossing with the identity. -/
theorem CoherentAt.involutive {c : Fin 2 → C} (h : CoherentAt R c) (s : A.Commutor) (hs : R.commutes s) :
    (s.β (c 0) (c 1)).hom ≫ (s.β (c 1) (c 0)).hom = 𝟙 _ := by
  let x : Term R c (c 0) := .var 0
  let y : Term R c (c 1) := .var 1
  exact h (by change ([0, 1] : List (Fin 2)).Nodup; decide) ((Generated.swap s hs x y).trans (.swap s hs y x)) (.refl _)

theorem Coherent.involutive (h : Coherent R) (s : A.Commutor) (hs : R.commutes s) :
    s.Involutive := by
  intro X Y
  let c (j : Fin 2) : C := match j.val with | 0 => X | _ => Y
  exact CoherentAt.involutive (c := c) (R := R) (@h _ c) s hs

/-- Comparing a block crossing with two single crossings gives the hexagon. -/
theorem CoherentAt.hexagon {c : Fin 3 → C} (h : CoherentAt R c) (s : A.Commutor) (hs : R.commutes s) :
    A.α (c 0) (c 1) (c 2) ≫ (s.β (c 0) (A.tensor (c 1) (c 2))).hom ≫ A.α (c 1) (c 2) (c 0) =
    A.right (s.β (c 0) (c 1)).hom (c 2) ≫ A.α (c 1) (c 0) (c 2) ≫ A.left (c 1) (s.β (c 0) (c 2)).hom := by
  let x : Term R c (c 0) := .var 0
  let y : Term R c (c 1) := .var 1
  let z : Term R c (c 2) := .var 2
  have a := (Generated.assoc x y z).trans
    ((Generated.swap s hs x (y.pair z)).trans (.assoc y z x))
  have b := ((Generated.swap s hs x y).pair (.refl z)).trans
    ((Generated.assoc y x z).trans ((Generated.refl y).pair (.swap s hs x z)))
  exact h (by change ([0, 1, 2] : List (Fin 3)).Nodup; decide) a b

theorem Coherent.hexagon (h : Coherent R) (s : A.Commutor) (hs : R.commutes s) :
    s.Hexagon := by
  intro X Y Z
  let c (j : Fin 3) : C := match j.val with | 0 => X | 1 => Y | _ => Z
  exact CoherentAt.hexagon (c := c) (R := R) (@h _ c) s hs

/-- Insert the constant between two variables. Contracting it in the two
possible directions gives the triangle of (5.3). -/
theorem CoherentAt.triangle {c : Fin 2 → C} (h : CoherentAt R c) (s : A.Commutor) (hs : R.commutes s)
    (K : C) (hk : R.ground K) :
    A.α (c 0) K (c 1) ≫ A.left (c 0) ((R.identity K hk).hom.app (c 1)) =
    A.right ((s.β (c 0) K).hom ≫ (R.identity K hk).hom.app (c 0)) (c 1) := by
  let x : Term R c (c 0) := .var 0
  let y : Term R c (c 1) := .var 1
  let k : Term R c K := .ground K hk
  have a := (Generated.assoc x k y).trans ((Generated.refl x).pair (.left K hk y))
  have b := ((Generated.swap s hs x k).trans (.left K hk x)).pair (.refl y)
  exact h (by change ([0, 1] : List (Fin 2)).Nodup; decide) a b

theorem Coherent.triangle (h : Coherent R) (s : A.Commutor) (hs : R.commutes s)
    (K : C) (hk : R.ground K) : s.Triangle (R.identity K hk) := by
  intro X Y
  let c (j : Fin 2) : C := match j.val with | 0 => X | _ => Y
  exact CoherentAt.triangle (c := c) (R := R) (@h _ c) s hs K hk

/-- Necessity of the remaining two diagrams in §5. -/
theorem Coherent.unitEquations (h : Coherent R) (s : A.Commutor) (hs : R.commutes s)
    (K : C) (hk : R.ground K) : s.UnitEquations (R.identity K hk) := by
  have : A.Coherent := ⟨R.iso, h.pentagon⟩
  exact s.unitEquations _ (h.triangle s hs K hk)

end CatLib.MacLane

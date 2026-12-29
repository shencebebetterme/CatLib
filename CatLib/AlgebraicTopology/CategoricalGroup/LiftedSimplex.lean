/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:23:23 +08:00
-/
module

public import CatLib.AlgebraicTopology.CategoricalGroup.PentagonNormalization

/-! # Rescaling the strict tetrahedra of a lifted simplex
-/

@[expose] public section
noncomputable section
namespace CatLib.CategoricalGroup.Pentagon

open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

universe u v w b c
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {A : Type w} [CommGroup A]
    {S : Products.{v,u,w,b,c} C A}

variable (D : Pentagon S) {ι κ : Type} [LinearOrder ι] [LinearOrder κ]
    (x : PreSimplex S ι)

/-- The elementary change of one tetrahedron. It does not affect
any repeated face. -/
def topChange (z : A) (i j l m : ι) : A :=
  if i < j ∧ j < l ∧ l < m then z else 1

theorem topChange_repeated (z : A) {i j l m : ι}
    (_ : i ≤ j) (_ : j ≤ l) (_ : l ≤ m) (e : i = j ∨ j = l ∨ l = m) :
    topChange z i j l m = 1 := by
  rcases e with rfl|rfl|rfl <;> simp [topChange]

variable {D} in
/-- Scalar multiplication of the strict associator of an actual
three-simplex. In particular it leaves the lower faces fixed. -/
def Simplex.scale (y : D.Simplex (Fin 4)) (z : A) : D.Simplex (Fin 4) where
  toPreSimplex := y.toPre.rescale (topChange z)
  pentagon {_ _ _ _ _} p q r s := by
    rw [D.rescale_repeated _ _ (topChange_repeated z) p q r s (by omega)]
    exact y.pentagon p q r s

/-- The fourth defect on a chain spanning four different vertices
can be cancelled by changing the last face only. -/
def lastChange (z : A) (i j l m : Fin 5) : A :=
  if m = 3 then topChange z i j l m else 1

theorem lastChange_repeated (z : A) {i j l m : Fin 5}
    (p : i ≤ j) (q : j ≤ l) (r : l ≤ m) (e : i = j ∨ j = l ∨ l = m) :
    lastChange z i j l m = 1 := by
  simp [lastChange,topChange_repeated z p q r e]

theorem lastChange_face (z : A) (d : Fin 5) (i j l m : Fin 4) :
    lastChange z (d.succAbove i) (d.succAbove j) (d.succAbove l) (d.succAbove m) =
      topChange (if d = 4 then z else 1) i j l m := by
  simp only [lastChange,topChange,Fin.succAbove_lt_succAbove_iff]
  by_cases h : i < j ∧ j < l ∧ l < m
  · have hm : m = 3 := by omega
    subst m
    fin_cases d <;> simp [h, Fin.succAbove]
  simp [h]

/-- Normalize a tetrahedron to an actual lift, with the strict
comparison unchanged. -/
def prepareThree (y : PreSimplex S (Fin 4)) : D.Simplex (Fin 4) where
  toPreSimplex := D.prepare y
  pentagon p q r s := D.prepare_repeated y p q r s (by omega)

/-- Normalize the degenerate parts and fill the remaining pentagon
by changing the last face. -/
def fillFour (y : PreSimplex S (Fin 5)) : D.Simplex (Fin 5) where
  toPreSimplex := (D.prepare y).rescale (lastChange (D.defect y 0 1 2 3 4))
  pentagon {i j l m n} p q r s := by
    by_cases h : i = j ∨ j = l ∨ l = m ∨ m = n
    · rw [D.rescale_repeated _ _ (lastChange_repeated _) p q r s h]
      exact D.prepare_repeated y p q r s h
    have e : i = 0 ∧ j = 1 ∧ l = 2 ∧ m = 3 ∧ n = 4 := by omega
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := e
    rw [D.rescale _ _ p q r s, D.prepare_strict _ (by decide : (0 : Fin 5) < 1)
      (by decide : (1 : Fin 5) < 2) (by decide : (2 : Fin 5) < 3)
      (by decide : (3 : Fin 5) < 4)]
    simp [lastChange,topChange]

theorem fillFour_face (y : PreSimplex S (Fin 5)) (d : Fin 5) :
    (D.fillFour y).pullback D d.succAboveOrderEmb.toOrderHom =
      (D.prepareThree (y.pullback d.succAboveOrderEmb.toOrderHom)).scale
        (if d = 4 then D.defect y 0 1 2 3 4 else 1) := by
  apply Simplex.toPre_injective
  change ((D.prepare y).rescale _).pullback _ = (D.prepare _).rescale _
  rw [rescale_pullback, D.prepare_pullback]
  apply congrArg
  exact funext fun i => funext fun j => funext fun l => funext fun m =>
    lastChange_face _ d i j l m

end CatLib.CategoricalGroup.Pentagon

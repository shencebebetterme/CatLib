/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:46:04 +08:00
-/
module

public import CatLib.RepresentationTheory.OrientedBrauer.PointEvaluation
public import CatLib.CategoryTheory.Monoidal.SignedInvolution

/-! # Skew specialization via an odd point

Give the singleton row the sign action of the two-element group.
The Koszul symmetry then makes its symmetric cap skew and changes
the sign of the closed circle.
-/

@[expose] public section
noncomputable section
namespace CatLib.OrientedBrauer.Skew
open CategoryTheory MonoidalCategory PartitionDiagram Involutions
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {k : Type} [Field k] (t : k)

/-- A singleton row in odd degree. -/
def oddPoint : Involutions.B ⥤ Row t where
  obj _ := point t
  map g := if @Eq ℤˣ g 1 then 𝟙 _ else -𝟙 _
  map_id _ := rfl
  map_comp f g := by
    change ℤˣ at f g
    change (if g * f = 1 then 𝟙 _ else -𝟙 _) = _
    rcases Int.units_eq_one_or f with rfl | rfl <;>
      rcases Int.units_eq_one_or g with rfl | rfl <;> simp

instance oddPair : ExactPairing (oddPoint t) (oddPoint t) where
  coevaluation' :=
    { app := fun _ => pointCup t
      naturality := by
        intro i j g
        change ℤˣ at g
        rcases Int.units_eq_one_or g with rfl | rfl <;>
          simp [oddPoint,neg_tensor_neg] }
  evaluation' :=
    { app := fun _ => pointCap t
      naturality := by
        intro i j g
        change ℤˣ at g
        rcases Int.units_eq_one_or g with rfl | rfl <;>
          simp [oddPoint,neg_tensor_neg] }
  coevaluation_evaluation' := by
    ext i
    exact (rowPairing (point t)).coevaluation_evaluation'
  evaluation_coevaluation' := by
    ext i
    exact (rowPairing (point t)).evaluation_coevaluation'

variable [NeZero (2:k)]

/-- The odd–odd crossing evaluated on the underlying singleton rows. -/
theorem odd_cross :
    ((Involutions.parity (Row t)).cross k (oddPoint t) (oddPoint t)).app Involutions.star =
      -(β_ (point t) (point t)).hom := by
  let L := oddPoint t
  have p : (Involutions.parity (Row t)).app L = -𝟙 _ := by
    apply NatTrans.ext
    funext i
    cases i
    rfl
  have e : Parity.even k (-𝟙 L) = 0 := by simp [Parity.even]
  have o : Parity.odd k (-𝟙 L) = 𝟙 _ := by
    rw [Parity.odd,sub_neg_eq_add,← two_smul k,inv_smul_smul₀ (NeZero.ne (2:k))]
  change ((Involutions.parity (Row t)).cross k L L).app _ = _
  rw [Parity.cross,Parity.sign,p,e,o,MonoidalPreadditive.zero_tensor,zero_add,
    id_tensorHom]
  have h : L ◁ (-𝟙 L) = -(L ◁ 𝟙 L) := (tensorLeft L).map_neg
  rw [h,whiskerLeft_id,Preadditive.neg_comp, Category.id_comp]
  rfl

theorem odd_circle :
    η_ (oddPoint t) (oddPoint t) ≫
      (Involutions.parity (Row t)).cross k (oddPoint t) (oddPoint t) ≫
      ε_ (oddPoint t) (oddPoint t) = -t • 𝟙 _ := by
  apply NatTrans.ext
  funext j
  cases j
  change pointCup t ≫ ((Involutions.parity (Row t)).cross k (oddPoint t)
    (oddPoint t)).app Involutions.star ≫ pointCap t = -t • 𝟙 (empty t)
  rw [odd_cross,Preadditive.neg_comp,Preadditive.comp_neg,point_circle,neg_smul]

theorem odd_cap :
    (Involutions.parity (Row t)).cross k (oddPoint t) (oddPoint t) ≫
      ε_ (oddPoint t) (oddPoint t) = -(ε_ (oddPoint t) (oddPoint t)) := by
  apply NatTrans.ext
  funext j
  cases j
  change ((Involutions.parity (Row t)).cross k (oddPoint t)
    (oddPoint t)).app Involutions.star ≫ pointCap t = -pointCap t
  rw [odd_cross,Preadditive.neg_comp,cap_swap]

/-- Evaluate the skew presentation and forget the parity. -/
def evaluateOdd : Word t (some (-1)) ⥤ Row (-t) :=
  letI := (Involutions.parity (Row (-t))).koszul k
  evaluate (t := t) (σ := some (-1)) (oddPoint (-t)) (oddPoint (-t))
    (fun _ => Iso.refl _) ((odd_circle (-t)).trans (by rw [neg_neg]))
    (fun h => by
      change _ = (-1:k) • _
      rw [Iso.refl_hom,id_tensorHom_id,Category.id_comp,neg_one_smul]
      exact odd_cap (-t)) ⋙ (evaluation Involutions.B (Row (-t))).obj Involutions.star

instance : (evaluateOdd t).Additive := by unfold evaluateOdd; infer_instance
instance : (evaluateOdd t).Linear k where
  map_smul := by rintro _ _ ⟨f⟩ r; rfl

end CatLib.OrientedBrauer.Skew

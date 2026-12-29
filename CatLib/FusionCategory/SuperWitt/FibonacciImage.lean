/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:22:09 +08:00
-/
module

public import CatLib.FusionCategory.SuperWitt.PropertySImage
public import CatLib.FusionCategory.Witt.PointedIsingFibonacci

/-! # The Fibonacci generators after superization

Both infinite cycles survive. The kernel theorem also separates their
span from the images of pointed categories.
-/

@[expose] public section
noncomputable section
namespace CatLib.SuperWitt
open Witt

variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]

def fibonacciImage (k : Type*) [Field k] [IsAlgClosed k] [CharZero k] :
    AddSubgroup (SuperWittGroup k) :=
  (fibonacciSubgroup k).map (baseChange k)

theorem fibonacci_mem_pointedImage_iff {x : WittGroup k} (h : x ∈ fibonacciSubgroup k) :
    baseChange k x ∈ (pointedSubgroup k).map (baseChange k) ↔ x = 0 :=
  propertyS_mem_pointedImage_iff (fibonacciSubgroup_le_propertyS h)

theorem injective_on_fibonacci :
    Set.InjOn (baseChange k) (fibonacciSubgroup k : Set (WittGroup k)) :=
  injective_on_propertyS.mono fibonacciSubgroup_le_propertyS

theorem fibonacciImage_disjoint :
    Disjoint (fibonacciImage k) ((pointedSubgroup k).map (baseChange k)) :=
  propertySImage_disjoint.mono_left (AddSubgroup.map_mono fibonacciSubgroup_le_propertyS)

/-- Superization retains the full rank-two free abelian subgroup. -/
def fibonacciImageEquiv (k : Type*) [Field k] [IsAlgClosed k] [CharZero k] :
    fibonacciSubgroup k ≃+ fibonacciImage k :=
  Coordinates.imageOfInjOn (baseChange k) _ injective_on_fibonacci

def fibonacciImageCoordinates : ℤ × ℤ ≃+ fibonacciImage ℂ :=
  fibonacciCoordinates.trans (fibonacciImageEquiv ℂ)

def fibonacciImageCoordinatesOver (k : Type*) [Field k] [IsAlgClosed k] [CharZero k] :
    ℤ × ℤ ≃+ fibonacciImage k :=
  (fibonacciCoordinatesOver k).trans (fibonacciImageEquiv k)

@[simp] theorem fibonacciImageCoordinatesOver_val (k : Type*) [Field k] [IsAlgClosed k]
    [CharZero k] (m n : ℤ) :
    (fibonacciImageCoordinatesOver k (m,n)).val =
      m • baseChange k (Witt.classOf (fibonacciModelOver k (false,false))) +
        n • baseChange k (Witt.classOf (fibonacciModelOver k (true,false))) := by
  change baseChange k (fibonacciCoordinatesOver k (m,n)).val = _
  rw [fibonacciCoordinatesOver_val,map_add,map_zsmul,map_zsmul]

@[simp] theorem fibonacciImageCoordinates_val (m n : ℤ) :
    (fibonacciImageCoordinates (m,n)).val =
      m • baseChange ℂ (Witt.classOf fibonacciModel) +
        n • baseChange ℂ (Witt.classOf yangLeeModel) := by
  change baseChange ℂ (fibonacciCoordinates (m,n)).val = _
  rw [fibonacciCoordinates_val,map_add,map_zsmul,map_zsmul]

/-- Split off the independent order-two semion class and odd prime blocks. -/
def pointedFibonacciImageCoordinates :
    ((ℤ × ℤ) × ZMod 2 × OddPointedCoordinates) ≃+ ↥(fibonacciImage ℂ ⊔ pointedImage) :=
  (fibonacciImageCoordinates.prodCongr pointedImageCoordinates).trans
    (Coordinates.combine fibonacciImage_disjoint)

def pointedFibonacciImageCoordinatesOver (k : Type*) [Field k] [IsAlgClosed k] [CharZero k] :
    ((ℤ × ℤ) × ZMod 2 × OddPointedCoordinates) ≃+
      ↥(fibonacciImage k ⊔ (pointedSubgroup k).map (baseChange k)) :=
  ((fibonacciImageCoordinatesOver k).prodCongr (pointedImageCoordinatesOver k)).trans
    (Coordinates.combine fibonacciImage_disjoint)

/-- The signed multiplicity test remains complete in the super-Witt group. -/
theorem fibonacci_words_eq_iff {L M : List (Witt.Model k)}
    (l : FibonacciProduct.Letters L) (m : FibonacciProduct.Letters M) :
    baseChange k (Witt.classOf (Witt.Model.tensorList L)) =
      baseChange k (Witt.classOf (Witt.Model.tensorList M)) ↔
      ∀ x, FibonacciProduct.signedMultiplicity L x = FibonacciProduct.signedMultiplicity M x := by
  rw [← FibonacciProduct.equal_iff l m]
  exact ⟨injective_on_fibonacci (FibonacciProduct.word_mem l) (FibonacciProduct.word_mem m),
    congrArg _⟩

end CatLib.SuperWitt

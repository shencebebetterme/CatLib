/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:22:09 +08:00
-/
module

public import CatLib.FusionCategory.SuperWitt.PointedCoordinates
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
    baseChange k x ∈ (pointedSubgroup k).map (baseChange k) ↔ x = 0 := by
  constructor
  · rintro ⟨y,p,e⟩
    have d : x - y ∈ isingSubgroup k := by
      rw [← kernel_eq_isingSubgroup,AddMonoidHom.mem_ker,map_sub,e,sub_self]
    exact AddSubgroup.disjoint_def.mp fibonacci_disjoint_pointed_ising h
      (AddSubgroup.mem_sup.mpr ⟨y,p,x-y,d,add_sub_cancel _ _⟩)
  rintro rfl
  rw [map_zero]
  exact AddSubgroup.zero_mem _

theorem injective_on_fibonacci :
    Set.InjOn (baseChange k) (fibonacciSubgroup k : Set (WittGroup k)) := by
  intro x hx y hy e
  apply sub_eq_zero.mp
  apply (fibonacci_mem_pointedImage_iff ((fibonacciSubgroup k).sub_mem hx hy)).mp
  rw [map_sub,e,sub_self]
  exact AddSubgroup.zero_mem _

theorem fibonacciImage_disjoint :
    Disjoint (fibonacciImage k) ((pointedSubgroup k).map (baseChange k)) := by
  rw [AddSubgroup.disjoint_def]
  rintro _ ⟨x,h,rfl⟩ p
  rw [(fibonacci_mem_pointedImage_iff h).mp p,map_zero]

/-- Superization retains the full rank-two free abelian subgroup. -/
def fibonacciImageEquiv (k : Type*) [Field k] [IsAlgClosed k] [CharZero k] :
    fibonacciSubgroup k ≃+ fibonacciImage k := by
  let f := ((baseChange k).comp (fibonacciSubgroup k).subtype).codRestrict (fibonacciImage k)
    (fun x => ⟨x.val,x.property,rfl⟩)
  refine AddEquiv.ofBijective f ⟨?_,?_⟩
  · intro x y e
    exact Subtype.ext (injective_on_fibonacci x.property y.property (congrArg Subtype.val e))
  intro z
  obtain ⟨x,h,e⟩ := z.property
  exact ⟨⟨x,h⟩,Subtype.ext e⟩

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

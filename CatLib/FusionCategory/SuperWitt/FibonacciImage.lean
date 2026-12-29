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

def fibonacciImage : AddSubgroup (SuperWittGroup ℂ) :=
  fibonacciSubgroup.map (baseChange ℂ)

theorem fibonacci_mem_pointedImage_iff {x : WittGroup ℂ} (h : x ∈ fibonacciSubgroup) :
    baseChange ℂ x ∈ pointedImage ↔ x = 0 := by
  constructor
  · rintro ⟨y,p,e⟩
    have d : x - y ∈ isingSubgroup ℂ := by
      rw [← kernel_eq_isingSubgroup,AddMonoidHom.mem_ker,map_sub,e,sub_self]
    exact AddSubgroup.disjoint_def.mp fibonacci_disjoint_pointed_ising h
      (AddSubgroup.mem_sup.mpr ⟨y,p,x-y,d,add_sub_cancel _ _⟩)
  rintro rfl
  rw [map_zero]
  exact AddSubgroup.zero_mem _

theorem injective_on_fibonacci :
    Set.InjOn (baseChange ℂ) (fibonacciSubgroup : Set (WittGroup ℂ)) := by
  intro x hx y hy e
  apply sub_eq_zero.mp
  apply (fibonacci_mem_pointedImage_iff (fibonacciSubgroup.sub_mem hx hy)).mp
  rw [map_sub,e,sub_self]
  exact AddSubgroup.zero_mem _

theorem fibonacciImage_disjoint : Disjoint fibonacciImage pointedImage := by
  rw [AddSubgroup.disjoint_def]
  rintro _ ⟨x,h,rfl⟩ p
  rw [(fibonacci_mem_pointedImage_iff h).mp p,map_zero]

/-- Superization retains the full rank-two free abelian subgroup. -/
def fibonacciImageCoordinates : ℤ × ℤ ≃+ fibonacciImage := by
  let f := ((baseChange ℂ).comp fibonacciSubgroup.subtype).codRestrict fibonacciImage
    (fun x => ⟨x.val,x.property,rfl⟩)
  refine fibonacciCoordinates.trans (AddEquiv.ofBijective f ⟨?_,?_⟩)
  · intro x y e
    exact Subtype.ext (injective_on_fibonacci x.property y.property (congrArg Subtype.val e))
  intro z
  obtain ⟨x,h,e⟩ := z.property
  exact ⟨⟨x,h⟩,Subtype.ext e⟩

@[simp] theorem fibonacciImageCoordinates_val (m n : ℤ) :
    (fibonacciImageCoordinates (m,n)).val =
      m • baseChange ℂ (Witt.classOf fibonacciModel) +
        n • baseChange ℂ (Witt.classOf yangLeeModel) := by
  change baseChange ℂ (fibonacciCoordinates (m,n)).val = _
  rw [fibonacciCoordinates_val,map_add,map_zsmul,map_zsmul]

/-- Split off the independent order-two semion class and odd prime blocks. -/
def pointedFibonacciImageCoordinates :
    ((ℤ × ℤ) × ZMod 2 × OddPointedCoordinates) ≃+ ↥(fibonacciImage ⊔ pointedImage) :=
  (fibonacciImageCoordinates.prodCongr pointedImageCoordinates).trans
    (Coordinates.combine fibonacciImage_disjoint)

/-- The signed multiplicity test remains complete in the super-Witt group. -/
theorem fibonacci_words_eq_iff {L M : List (Witt.Model ℂ)}
    (l : FibonacciProduct.Letters L) (m : FibonacciProduct.Letters M) :
    baseChange ℂ (Witt.classOf (Witt.Model.tensorList L)) =
      baseChange ℂ (Witt.classOf (Witt.Model.tensorList M)) ↔
      ∀ x, FibonacciProduct.signedMultiplicity L x = FibonacciProduct.signedMultiplicity M x := by
  rw [← FibonacciProduct.equal_iff l m]
  exact ⟨injective_on_fibonacci (FibonacciProduct.word_mem l) (FibonacciProduct.word_mem m),
    congrArg _⟩

end CatLib.SuperWitt

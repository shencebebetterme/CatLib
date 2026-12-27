/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:16:02 +08:00
-/
module

public import CatLib.TwoCategory.Structural.Dimension.Basic
public import CatLib.TwoCategory.Local.TrivialComponent
public import CatLib.TwoCategory.Local.TwoVect.Finite

/-! # Biequivalence invariance of higher dimension

Local equivalences preserve and reflect linkedness. Hence they induce
injections on components, and essential surjectivity gives bijectivity.
For invariance of the dimension only the functors on loops at simple
objects need be linear.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory
open CategoryTheory Bicategory
set_option backward.isDefEq.respectTransparency false
variable (k : Type*) [Field k] {B D : Type*} [Bicategory B] [Bicategory D]
    [∀ X Y : B, Abelian (X ⟶ Y)] [∀ X Y : B, Linear k (X ⟶ Y)]
    [LocallyFiniteSemisimple k B] [HasAdjoints B]
    [∀ X Y : D, Abelian (X ⟶ Y)] [∀ X Y : D, Linear k (X ⟶ Y)]
    [LocallyFiniteSemisimple k D] [HasAdjoints D]

/-- The bijection on components sends `[X]` to `[F X]`. -/
def Biequivalence.componentEquiv (e : Biequivalence B D) : Components k B ≃ Components k D := by
  let f (X : {X : B // SimpleObject X}) : {Y : D // SimpleObject Y} :=
    ⟨e.functor.obj X.1, (e.simpleObject_iff X.1).mp X.2⟩
  refine Equiv.ofBijective (Quotient.map f (fun X Y h => (e.linked_iff _ _).mp h)) ⟨?_, ?_⟩
  · intro a b
    induction a using Quotient.inductionOn with
    | _ X =>
      induction b using Quotient.inductionOn with
      | _ Y => exact fun h => Quotient.sound ((e.linked_iff _ _).mpr (Quotient.exact h))
  · intro c
    induction c using Quotient.inductionOn with
    | _ Y =>
      obtain ⟨X, ⟨i⟩⟩ := e.isBiequivalence.onObjects Y.val
      let := Y.property
      let hs := (simpleObject_iff_of_equivalence i).mpr Y.property
      let := (e.simpleObject_iff X).mpr hs
      exact ⟨componentOf k X, componentOf_eq k i⟩

@[simp] theorem Biequivalence.componentEquiv_apply (e : Biequivalence B D)
    (X : B) [SimpleObject X] [SimpleObject (e.functor.obj X)] :
    e.componentEquiv k (componentOf k X) = componentOf k (e.functor.obj X) := rfl

variable [IsAlgClosed k]

/-- An equivalence on this one hom category is enough to preserve
`loopDim k X`, provided the induced functor is linear. -/
theorem loopDim_map (F : Pseudofunctor B D) (X : B) [SimpleObject X] [SimpleObject (F.obj X)]
    [(F.mapFunctor X X).IsEquivalence] [(F.mapFunctor X X).Linear k] :
    loopDim k X = loopDim k (F.obj X) := by
  let := endFusion k X
  let := endFusion k (F.obj X)
  let : (Gray.onEnd F X).IsEquivalence := inferInstanceAs (F.mapFunctor X X).IsEquivalence
  let : (Gray.onEnd F X).asEquivalence.functor.Monoidal :=
    inferInstanceAs (Gray.onEnd F X).Monoidal
  let : (Gray.onEnd F X).asEquivalence.functor.Linear k :=
    inferInstanceAs ((F.mapFunctor X X).Linear k)
  exact FusionCategory.intrinsicDim_equivalence (k := k) (Gray.onEnd F X).asEquivalence

variable [CharZero k] (e : Biequivalence B D)

/-- The induced bijection preserves the global dimension of each component. -/
theorem Biequivalence.componentDim_eq
    (lin : ∀ X : B, SimpleObject X → (e.functor.mapFunctor X X).Linear k) (c : Components k B) :
    componentDim k c = componentDim k (e.componentEquiv k c) := by
  induction c using Quotient.inductionOn with
  | _ X =>
    let := X.property
    let := (e.simpleObject_iff X.1).mp X.2
    let := e.isBiequivalence.onHom X.1 X.1
    let := lin X.1 X.2
    exact (componentDim_componentOf k X.1).trans ((loopDim_map k e.functor X.1).trans
      (componentDim_componentOf k (e.functor.obj X.1)).symm)

theorem Biequivalence.dimension_eq [Finite (Components k B)] [Finite (Components k D)]
    (lin : ∀ X : B, SimpleObject X → (e.functor.mapFunctor X X).Linear k) :
    dimension k B = dimension k D := by
  let := Fintype.ofFinite (Components k B)
  rw [dimension_eq_sum, dimension_eq_sum_equiv k D (e.componentEquiv k)]
  exact Finset.sum_congr rfl fun c _ => congrArg Inv.inv (e.componentDim_eq k lin c)

end CatLib.TwoCategory

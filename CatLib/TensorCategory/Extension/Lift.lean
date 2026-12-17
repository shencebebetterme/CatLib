/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:48:03 +08:00
-/
module

public import CatLib.TensorCategory.Extension.ThirdObstruction
public import CatLib.TensorCategory.Extension.Action

/-! # Vanishing of `O₃` and categorical actions

A lift of `ρ : G →* Autᵇʳ(C)` is a coherent categorical action with
`k`-linear braided tensor functors of the prescribed isomorphism classes.
The obstruction criterion applies, in particular, to `C = Center D`.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory
namespace CatLib
set_option backward.isDefEq.respectTransparency false

open CategoricalGroupAction

universe u v
variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [Preadditive C] [Linear k C]

/-- The linear braided autoequivalence defined by one element of a braided action. -/
def CategoricalGroupAction.braidedEquivalence (k : Type*) [Field k] {G : Type*} [Group G]
    (C : Type*) [Category* C] [MonoidalCategory C] [BraidedCategory C] [Preadditive C] [Linear k C]
    [CategoricalGroupAction G C] [TensorGroupAction k G C] [IsBraidedGroupAction G C] (g : G)
    [(act C g).Additive] :
    LinearBraidedEquivalence k C C where
  equiv := equivalence C g
  braided := IsBraidedGroupAction.braidedFunctor g
  additive := inferInstanceAs (act C g).Additive
  linear := inferInstanceAs ((act C g).Linear k)

namespace BraidedAutEquivClass

variable {G : Type*} [Group G] (ρ : G →* BraidedAutEquivClass k C)

/-- A coherent lift, including the action on actual objects and morphisms,
the tensorators and the intertwining equation for the braiding. -/
structure Lift where
  [action : CategoricalGroupAction G C]
  [tensor : TensorGroupAction k G C]
  [braided : IsBraidedGroupAction G C]
  [additive (g : G) : (act C g).Additive]
  represents : ∀ g, of (braidedEquivalence k C g) = ρ g

variable {ρ}

/-- An associative comparison system realizes the prescribed classes as a
braided group action. The unit comparison is recovered from multiplication. -/
def Representatives.Comparisons.Associative.lift {R : Representatives ρ} {m : R.Comparisons}
    (h : m.Associative) : Lift ρ where
  action := h.action
  tensor := h.tensorAction
  braided := h.braidedAction
  additive g := inferInstanceAs (R.F g).Additive
  represents g := by
    rw [← R.represents g, of_eq_iff]
    exact ⟨Iso.refl (R.F g), inferInstanceAs (NatTrans.IsMonoidal (𝟙 (R.F g)))⟩

namespace Lift
variable (L : Lift ρ)

/-- Forget the coherence of a lift but keep its actual action functors. -/
def representatives : Representatives ρ :=
  letI := L.action
  letI := L.tensor
  letI := L.braided
  letI (g : G) := L.additive g
  ⟨fun g => braidedEquivalence k C g, L.represents⟩

/-- Multiplication maps supplied by an existing action. -/
def comparisons : L.representatives.Comparisons :=
  letI := L.action
  letI := L.tensor
  letI := L.braided
  { iso := mulIso C, monoidal := fun a b => inferInstanceAs (mulIso C a b).hom.IsMonoidal }

/-- The action pentagon is precisely the associativity of its multiplication maps. -/
theorem associative : L.comparisons.Associative := by
  let := L.action
  let := L.tensor
  let := L.braided
  intro a b c
  apply Iso.ext
  ext X
  change (mulIso C a b).hom.app ((act C c).obj X) ≫
    L.comparisons.cmp (a*b) c _ (mul_assoc a b c) X =
    𝟙 _ ≫ (act C a).map ((mulIso C b c).hom.app X) ≫ (mulIso C a (b*c)).hom.app X
  rw [L.comparisons.cmp_transport, Category.id_comp]
  exact (mulIso_assoc a b c X).symm

end Lift

/-- A homomorphism to isomorphism classes of linear braided tensor
autoequivalences lifts to a braided categorical group action iff `O₃ = 0`. -/
theorem obstruction₃_eq_zero_iff_lift {G : Type (max u v)} [Group G]
    (ρ : G →* BraidedAutEquivClass k C) : obstruction₃ ρ = 0 ↔ Nonempty (Lift ρ) := by
  constructor
  · intro h
    obtain ⟨m, hm⟩ := (obstruction₃_eq_zero_iff (representatives ρ)).mp h
    exact ⟨hm.lift⟩
  · rintro ⟨L⟩
    exact (obstruction₃_eq_zero_iff L.representatives).mpr ⟨L.comparisons, L.associative⟩

end BraidedAutEquivClass
end CatLib

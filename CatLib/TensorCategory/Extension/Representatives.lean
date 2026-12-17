/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:38:33 +08:00
-/
module

public import CatLib.TensorCategory.Extension.TensorAut
public import CatLib.TensorCategory.BraidedAutoequivalence

/-! # Representatives and coefficient action of an outer braided action

An outer action is a homomorphism `G →* BraidedAutEquivClass k C`.
Choosing a representative for every group element gives functors `T g`,
and compatible classes give pairwise isomorphisms `T g ∘ T h ≅ T (g*h)`.
No associativity is imposed on these choices. The action on `Aut⊗(𝟭 C)`
already descends to the group of isomorphism classes.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory
namespace CatLib
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [CommSemiring k] {C : Type*} [Category* C] [MonoidalCategory C]
  [BraidedCategory C] [Preadditive C] [Linear k C]

namespace BraidedAutEquivClass

/-- Conjugation on tensor automorphisms of the identity, independent of
the representative of a braided autoequivalence. -/
def coefficientAction (k C : Type*) [CommSemiring k] [Category* C] [MonoidalCategory C]
    [BraidedCategory C] [Preadditive C] [Linear k C] :
    BraidedAutEquivClass k C →* MulAut (TensorIdentityAut C) where
  toFun := Quotient.lift (fun e : LinearBraidedEquivalence k C C =>
    TensorIdentityAut.transportEquiv e.equiv) (by
      rintro e f ⟨i,_⟩
      exact MulEquiv.ext (TensorIdentityAut.transport_congr e.equiv i))
  map_one' := by
    apply MulEquiv.ext
    intro s
    apply TensorIdentityAut.ext
    intro X
    exact TensorIdentityAut.transport_app (LinearBraidedEquivalence.refl (k := k) (C := C)).equiv s X
  map_mul' := by
    intro a b
    refine Quotient.inductionOn₂ a b fun e f => ?_
    apply MulEquiv.ext
    intro s
    apply TensorIdentityAut.ext_of_equivalence (f.trans e).equiv
    intro X
    change (TensorIdentityAut.transport (f.trans e).equiv s).app _ =
      (TensorIdentityAut.transport e.equiv (TensorIdentityAut.transport f.equiv s)).app
        (e.equiv.functor.obj (f.equiv.functor.obj X))
    rw [TensorIdentityAut.transport_app, TensorIdentityAut.transport_app]
    exact TensorIdentityAut.transport_app (f.trans e).equiv s X

variable {G : Type*} [Group G] (ρ : G →* BraidedAutEquivClass k C)

/-- The coefficient module of `ρ`, in multiplicative notation. -/
abbrev coefficients : G →* MulAut (TensorIdentityAut C) :=
  (coefficientAction k C).comp ρ

/-- Actual linear braided tensor autoequivalences `T g` in the classes `ρ g`. -/
structure Representatives where
  T : G → LinearBraidedEquivalence k C C
  represents : ∀ g, of (T g) = ρ g

/-- A choice of representatives exists for every outer action. -/
def representatives : Representatives ρ where
  T g := Quotient.out (ρ g)
  represents g := Quotient.out_eq (ρ g)

namespace Representatives
variable {ρ} (R : Representatives ρ)

/-- The endofunctor underlying the chosen representative of `g`. -/
abbrev F (g : G) := (R.T g).equiv.functor

/-- The action on coefficients is characterized by `(g ⋅ s)_(T g X) = T g(s_X)`. -/
theorem coefficients_app (g : G) (s : TensorIdentityAut C) (X : C) :
    (coefficients ρ g s).app ((R.F g).obj X) = (R.F g).map (s.app X) := by
  change (coefficientAction k C (ρ g) s).app _ = _
  rw [← R.represents g]
  exact TensorIdentityAut.transport_app (R.T g).equiv s X

/-- A multiplication system on `T` before imposing the associativity equation. -/
structure Comparisons where
  iso (g h : G) : R.F h ⋙ R.F g ≅ R.F (g*h)
  [monoidal (g h : G) : (iso g h).hom.IsMonoidal]

attribute [instance] Comparisons.monoidal

/-- The homomorphism property of `ρ` supplies a multiplication system. -/
def comparisons : R.Comparisons := by
  have h (g h : G) : ((R.T h).trans (R.T g)).Isomorphic (R.T (g*h)) := by
    rw [← of_eq_iff, ← of_mul, R.represents, R.represents, R.represents, map_mul]
  exact { iso := fun g t => (h g t).choose, monoidal := fun g t => (h g t).choose_spec }

end Representatives
end BraidedAutEquivClass
end CatLib

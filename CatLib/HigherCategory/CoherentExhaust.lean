/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.HigherCategory.HomotopyPullback.Laws
public import CatLib.HigherCategory.MonoWeakEquivalence
public import Mathlib.AlgebraicTopology.SimplicialSet.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
public import Mathlib.CategoryTheory.Category.Pointed
public import Mathlib.CategoryTheory.CodiscreteCategory
public import Mathlib.CategoryTheory.Elements
public import Mathlib.CategoryTheory.Functor.Currying
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Monoidal.FunctorCategory
public import Mathlib.CategoryTheory.Pi.Basic
public import Mathlib.CategoryTheory.Products.Basic
public import Mathlib.CategoryTheory.Subfunctor.Basic

@[expose] public section
/-! # Homotopy coherent natural transformations out of a covered diagram of sets -/

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite
  MorphismProperty

universe u

namespace HigherCat

/-- A map that lifts against all monomorphisms is a weak homotopy equivalence: it has a section,
which is an inverse up to homotopy. -/
theorem isWeakEquivalence_of_rlp_monomorphisms {E B : SSet.{u}} {p : E ⟶ B}
    (hp : (monomorphisms SSet.{u}).rlp p) : IsWeakEquivalence p := by
  have := hp (⊥ : B.Subcomplex).ι (monomorphisms.infer_property _)
  have sqs : CommSq (SSet.Subcomplex.isInitialBot.to E) (⊥ : B.Subcomplex).ι p (𝟙 B) :=
    ⟨SSet.Subcomplex.isInitialBot.hom_ext _ _⟩
  let j : (∂Δ[1] : SSet.{u}) ⊗ E ⟶ (Δ[1] : SSet.{u}) ⊗ E :=
    (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι ▷ E
  have : Mono j := (NatTrans.mono_iff_mono_app _).2 fun n => (mono_iff_injective _).2
    fun a b h => Prod.ext (Subtype.ext (congrArg Prod.fst h :)) (congrArg Prod.snd h :)
  have := hp j (monomorphisms.infer_property _)
  have hs : ∀ n (y : B.obj n), p.app n (sqs.lift.app n y) = y := fun n y =>
    congrArg (fun f : B ⟶ B => f.app n y) sqs.fac_right
  have sq : CommSq (boundaryOneTensorDesc (p ≫ sqs.lift) (𝟙 E)) j p (snd _ _ ≫ p) := ⟨by
    ext n ⟨v, x⟩
    change p.app n (if SSet.stdSimplex.asOrderHom v.1 0 = 0 then sqs.lift.app n (p.app n x)
      else x) = p.app n x
    split_ifs
    · exact hs n _
    · rfl⟩
  obtain ⟨e₀, e₁⟩ := incl_comp_eq_of_boundary_ι_whiskerRight_comp_eq sq.fac_left
  refine isWeakEquivalence_of_homotopyInverse p sqs.lift (HomotopyClass.mk_eq_of_homotopy ?_)
    (congrArg HomotopyClass.mk sqs.fac_right)
  exact
    { h := (β_ E Δ[1]).hom ≫ sq.lift
      h₀ := by
        refine Eq.trans ?_ e₀
        ext n x
        rfl
      h₁ := by
        refine Eq.trans ?_ e₁
        ext n x
        rfl
      rel := by
        ext _ ⟨⟨_, hx⟩, _⟩
        simp at hx }

variable {D : Type} [SmallCategory D] {G : D ⥤ SSet.{u}}

end HigherCat

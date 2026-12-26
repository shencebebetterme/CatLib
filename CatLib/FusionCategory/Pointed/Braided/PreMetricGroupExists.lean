/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.SimpleGroup.Properties
public import CatLib.FusionCategory.Pointed.Braided.MugerCentre.Properties
public import Mathlib.Algebra.Group.Shrink
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Logic.Small.Basic

@[expose] public section
open CatLib
/-!
# A pre-metric group of a pointed braided fusion category

A pointed braided fusion category has, in every universe, a finite abelian group that lists its
simple objects; with the self-braiding scalars it is a pre-metric group.

* `CatLib.TensorCategory.exists_preMetricGroup_of_isPointed`: existence of that pre-metric group.
-/

universe t w v u

namespace CatLib.TensorCategory

open CategoryTheory MonoidalCategory

/-- A pointed braided fusion category over an algebraically closed field has a pre-metric group,
in any universe, whose elements list the simple objects and whose form gives the scalars of
their self-braidings. -/
theorem exists_preMetricGroup_of_isPointed (k : Type w) [Field k] [IsAlgClosed k] (C : Type u)
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C]
    [AdmitsFusion k C] (hC : CatLib.IsPointedTensorCategory (C := C)) :
    ∃ P : PreMetricGroup.{t} kˣ, ∃ x : Multiplicative P.carrier → C,
      IsGroupOfSimples x ∧ ∀ (g : Multiplicative P.carrier) (X : C), Nonempty (X ≅ x g) →
        (β_ X X).hom = ((P.form g.toAdd).toMul : k) • 𝟙 (X ⊗ X) := by
  have h1 : Simple (𝟙_ C) := AdmitsTensor.simple_unit k C
  have : Finite (SimpleClass C) := SimpleClass.finite_of_admits k C
  let y (a : (Skeleton C)ˣ) := ((simpleClassEquivTensorUnits hC).symm a).rep
  have hy : IsGroupOfSimples y := hC.isGroupOfSimples
  let : CommGroup (Skeleton C)ˣ :=
    { (inferInstance : Group (Skeleton C)ˣ) with mul_comm := fun g h => hy.mul_comm g h }
  have : Finite (Skeleton C)ˣ := hy.finite
  let A : Type t := Shrink.{t} (Additive (Skeleton C)ˣ)
  let e : A ≃+ Additive (Skeleton C)ˣ := Shrink.addEquiv
  have : Finite A := Finite.of_equiv _ e.toEquiv.symm
  have hx : IsGroupOfSimples fun g : Multiplicative A => y (e g.toAdd).toMul :=
    hy.comp_mulEquiv (AddEquiv.toMultiplicativeLeft e : Multiplicative A ≃* (Skeleton C)ˣ)
  obtain ⟨Q, hQ⟩ := hx.exists_quadraticMap (k := k)
  exact ⟨{ carrier := A, form := Q }, _, hx, hQ⟩

end CatLib.TensorCategory

/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from quantum-topology, Lemmas.Grothendieck.PerronValues.
-/
module
public import CatLib.TensorCategory.Grothendieck.PerronValues
public import CatLib.TensorCategory.Functor.Equivalence.Properties
public import CatLib.TensorCategory.SimpleClassSum.Properties
public import CatLib.TensorCategory.Vec.Properties

@[expose] public section
open CatLib
section

/-! # The dimension character of a Grothendieck ring -/

namespace CatLib.GrothendieckRing

open CatLib.TensorCategory

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module

universe w v u

section VecValues

variable (k : Type w) [Field k]

/-- In the category of finite-dimensional vector spaces, the largest non-negative real
eigenvalue of left multiplication by the class of `V` on `ℝ ⊗ Gr` is the dimension of `V`. -/
theorem perronEigenvalue_mk_fgModuleCat (V : FGModuleCat.{w} k) :
    ZPlusRingB.perronEigenvalue (of V : GrothendieckRing (FGModuleCat.{w} k)) = finrank k V := by
  obtain ⟨n, S, hS, hS'⟩ := fgModuleCat_finite_simples (k := k)
  exact perronEigenvalue_mk_eq_finrank_obj (𝟭 (FGModuleCat.{w} k)) S hS hS' V

end VecValues

end CatLib.GrothendieckRing

end

section

/-! # Values of the largest eigenvalue of multiplication by a class -/

open scoped TensorProduct

namespace CatLib.GrothendieckRing

open CatLib.TensorCategory

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module ZPlusRingB

universe w v u

section Vec

variable (k : Type w) [Field k]

/-- Any two simple finite-dimensional vector spaces are isomorphic, so there is at most one
isomorphism class of simple objects. -/
theorem subsingleton_simpleClass_fgModuleCat : Subsingleton (SimpleClass (FGModuleCat.{w} k)) := by
  refine ⟨fun a b => ?_⟩
  exact SimpleClass.eq_of_iso
    ((fgModuleCat_simple_iso a.rep).some ≪≫ (fgModuleCat_simple_iso b.rep).some.symm)

/-- For finite-dimensional vector spaces, the sum over the isomorphism classes of simple
objects of the squares of the largest eigenvalues of their classes is `1`. -/
theorem finsum_simpleClass_fgModuleCat :
    ∑ᶠ a : SimpleClass (FGModuleCat.{w} k),
      perronEigenvalue (of a.rep : GrothendieckRing (FGModuleCat.{w} k)) ^ 2 = 1 := by
  have := subsingleton_simpleClass_fgModuleCat k
  have hk : Simple (FGModuleCat.of k k) := fgModuleCat_simple_field
  rw [finsum_eq_single _ (SimpleClass.of (FGModuleCat.of k k))
    (fun a ha => absurd (Subsingleton.elim _ _) ha), perronEigenvalue_mk_fgModuleCat,
    fgModuleCat_finrank_eq_one_of_simple]
  simp

end Vec

end CatLib.GrothendieckRing

end

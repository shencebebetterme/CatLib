/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Coproducts of nonzero objects in a linear category with finite-dimensional endomorphisms.
-/
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.CategoryTheory.Simple
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.Noetherian.Basic

@[expose] public section
/-! # Coproducts of families of nonzero objects -/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits

universe w w' v u

variable {C : Type u} [Category.{v} C]

section Idempotents

variable [HasZeroMorphisms C] {ι : Type w} {S : ι → C} {c : Cofan S}

open Classical in
/-- The projection of a coproduct to one of its summands: it restricts to the identity on the
summand `S i` and to zero on every other summand. -/
noncomputable def cofanProj (hc : IsColimit c) (i : ι) : c.pt ⟶ S i :=
  Cofan.IsColimit.desc hc fun j => if h : j = i then eqToHom (congrArg S h) else 0

open Classical in
/-- An inclusion of a coproduct followed by a projection is an identity or zero. -/
theorem cofan_inj_cofanProj (hc : IsColimit c) (i j : ι) :
    c.inj j ≫ cofanProj hc i = if h : j = i then eqToHom (congrArg S h) else 0 := by
  simp [cofanProj]

/-- The inclusion of a summand followed by the projection to it is the identity. -/
@[simp]
theorem cofan_inj_cofanProj_self (hc : IsColimit c) (i : ι) :
    c.inj i ≫ cofanProj hc i = 𝟙 (S i) := by
  simp [cofan_inj_cofanProj]

end Idempotents

section ZeroMorphisms

variable [HasZeroMorphisms C]

/-- The point of a bilimit bicone over a finite family is a coproduct of the family, here
indexed by a lift of `Fin n` to any universe. -/
theorem exists_cofan_of_bicone {n : ℕ} {T : Fin n → C} (b : Bicone T) (hb : b.IsBilimit) :
    ∃ c : Cofan (fun i : ULift.{w} (Fin n) => T i.down), Nonempty (IsColimit c) ∧
      Nonempty (b.pt ≅ c.pt) := by
  let e : ULift.{w} (Fin n) ≃ Fin n := Equiv.ulift
  have h := (b.whiskerIsBilimitIff e).symm hb
  exact ⟨(b.whisker e).toCocone, ⟨h.isColimit⟩, ⟨Iso.refl _⟩⟩

end ZeroMorphisms

end TensorCat

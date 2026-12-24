/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 07:54:36 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Bar.Representable
public import CatLib.CategoryTheory.Homological.Relative.Retracts
public import CatLib.CategoryTheory.Homological.Bar.Outermost

/-! # Changing the projective class of a bar resolution

For a composite adjunction it suffices that the successive arguments
of the outer left adjoint are projective relative to the inner one.
This criterion works in preadditive categories.
-/

@[expose] public section
noncomputable section
namespace CatLib.Bar
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe v
variable {C D E : Type*} [Category.{v} C] [Category.{v} D] [Category* E]
  [Preadditive C] {U : C ⥤ D} {L : D ⥤ C} {V : D ⥤ E} {M : E ⥤ D}
  (a : L ⊣ U) (b : M ⊣ V)
local notation "c₀" => Adjunction.comp b a

open Augmented

/-- If the projectives of `S` are projective for `T`, a `T`-resolution
is an `S`-resolution as soon as its terms are `S`-projective. -/
theorem changeComonad {P : Augmented C} {T S : Comonad C} (r : P.ComonadResolves T)
    (test : ∀ X, IsSplitEpi (T.ε.app (S.obj X)))
    (terms : ∀ n, IsSplitEpi (S.ε.app (P.obj (n+1)))) : P.ComonadResolves S where
  projective := terms
  first X := r.toExactFor.liftFirst (test X)
  exact n X := r.toExactFor.liftNext (test X) n

include a in
omit [Preadditive C] in
theorem projective_composite {Z : D} (h : IsProjectiveRelativeTo V Z) :
    IsProjectiveRelativeTo (U ⋙ V) (L.obj Z) := by
  intro P Q j hj f
  let : IsSplitEpi (V.map (U.map j)) := hj
  obtain ⟨g, hg⟩ := h (U.map j) (a.homEquiv _ _ f)
  exact ⟨(a.homEquiv Z P).symm g, by
    rw [← a.homEquiv_naturality_right_symm, hg, Equiv.symm_apply_apply]⟩

/-- A single bar resolution computes for the composite adjunction. -/
theorem compositeResolves (X : C)
    (h : ∀ n, IsProjectiveRelativeTo V (U.obj (term (U ⋙ L) n X))) :
    (augmented a.counit X).ComonadResolves (c₀).toComonad := by
  refine changeComonad (comonadResolves a.toComonad X) (fun Z => ?_) (fun n => ?_)
  · exact (IsProjectiveRelativeTo.iff_split_counit a).mp (projective_free a (M.obj (V.obj (U.obj Z))))
  · apply (IsProjectiveRelativeTo.iff_split_counit (c₀)).mp
    exact (projective_composite a (h n)).of_iso (outer (U ⋙ L) n X)

def compositeEquiv (k : Type*) [CommRing k] [Linear k C] (X Y : C) (n : ℕ)
    (h : ∀ i, IsProjectiveRelativeTo V (U.obj (term (U ⋙ L) i X))) :
    (complex a.counit X k Y).homology n ≃ₗ[k] (complex (c₀).counit X k Y).homology n :=
  (compositeResolves a b X h).representableEquiv k (comonadResolves (c₀).toComonad X)
    (Iso.refl X) Y n

end CatLib.Bar

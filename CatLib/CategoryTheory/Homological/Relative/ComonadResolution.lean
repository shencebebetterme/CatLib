/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 02:42:00 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Relative.ComonadExact
public import CatLib.CategoryTheory.Homological.Bar.ResolutionIndependence

/-! # Comonad resolutions coincide with relative projective resolutions

FGS Proposition 2.17, using the Hom test for every term of the
augmented complex, including its augmentation.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {C D : Type*} [Category* C] [Category* D] [Abelian C]
  {U : C ⥤ D} {L : D ⥤ C} (a : L ⊣ U)
local notation "G" => Adjunction.toComonad a

namespace Augmented

/-- Projectivity and exactness expressed just in terms of the comonad. -/
structure ComonadResolves (P : Augmented C) (T : Comonad C) : Prop where
  projective : ∀ n, IsSplitEpi (T.ε.app (P.obj (n+1)))
  first : ∀ (V : C) (b : T.obj V ⟶ P.obj 0), ∃ x, x ≫ P.d 0 = b
  exact : ∀ n, ComonadExact T (ShortComplex.mk _ _ (P.square n))

variable {P : Augmented C}

theorem ComonadResolves.split (h : P.ComonadResolves (G)) : IsSplitEpi (U.map (P.d 0)) := by
  obtain ⟨x, hx⟩ := h.first _ (a.counit.app _)
  exact IsSplitEpi.mk' ⟨a.unit.app _ ≫ U.map x, by
    rw [assoc, ← U.map_comp, hx, a.right_triangle_components]⟩

theorem ComonadResolves.allowable [Preadditive D] [U.Additive] (h : P.ComonadResolves (G)) :
    ∀ n, Allowable U (P.d n) := by
  intro n
  induction n with
  | zero =>
    let := h.split a
    exact ⟨section_ (U.map (P.d 0)), by rw [IsSplitEpi.id, comp_id]⟩
  | succ n ih => exact (h.exact n).allowable a ih

theorem ComonadResolves.relative [Preadditive D] [U.Additive] [U.Faithful]
    (h : P.ComonadResolves (G)) : P.Resolves U where
  projective n := (IsProjectiveRelativeTo.iff_split_counit a).mpr (h.projective n)
  allowable := h.allowable a
  epi := by
    let := h.split a
    exact U.epi_of_epi_map inferInstance
  exact n := (h.exact n).exact a

theorem Resolves.comonad [U.PreservesMonomorphisms] [U.PreservesEpimorphisms]
    (h : P.Resolves U) : P.ComonadResolves (G) where
  projective n := (IsProjectiveRelativeTo.iff_split_counit a).mp (h.projective n)
  first V b := h.first (Bar.projective_free a (U.obj V)) b
  exact n := ComonadExact.of_allowable a (h.exact n) (h.allowable (n+1))

theorem comonad_iff_relative [Preadditive D] [U.Additive] [U.Faithful]
    [U.PreservesMonomorphisms] [U.PreservesEpimorphisms] :
    P.ComonadResolves (G) ↔ P.Resolves U :=
  ⟨ComonadResolves.relative a, Resolves.comonad a⟩

end Augmented

namespace Augmented

variable {P : Augmented C} [Preadditive D] [U.Additive] [U.Faithful]
    [U.PreservesMonomorphisms] [U.PreservesEpimorphisms]

/-- Compute relative Ext with any resolution satisfying the comonad test. -/
def ComonadResolves.comparison (h : P.ComonadResolves (G))
    (k : Type*) [CommRing k] [Linear k C] (N : C) (n : ℕ) :
    (P.complex k N).homology n ≃ₗ[k] Bar.relativeExt a (P.obj 0) k N n :=
  resolutionEquiv k (Bar.resolution a _) (h.relative a) (Iso.refl _) N n

end Augmented

end CatLib

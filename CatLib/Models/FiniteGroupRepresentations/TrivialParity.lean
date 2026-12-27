/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:00:38 +08:00
-/
module

public import CatLib.Models.FiniteGroupRepresentations.Parity

/-! # Trivial parity recovers the unsigned symmetry

Extracted from Ce Shen’s proof of the symmetric dimension-two classification.
Only the invertibility of two is required.
-/

@[expose] public section
noncomputable section
namespace CatLib.Tannaka
open CategoryTheory MonoidalCategory
universe w
variable (k : Type w) [Field k] [NeZero (2 : k)] {G : Type w} [Group G]

/-- Trivial group parity recovers the usual symmetry. -/
theorem trivial_crossing (X Y : FDRep k G) :
    ((representationSymmetry k (1 : G) (by simp) (by simp)).braiding X Y).hom = (β_ X Y).hom := by
  let p := groupParity (FGModuleCat k) (1 : G) (by simp) (by simp)
  have e (W : FDRep k G) : p.app W = 𝟙 W := by
    apply Action.hom_ext
    exact congrArg End.asHom (map_one (Action.ρ W))
  change Parity.sign k (p.app X) (p.app Y) ≫ (β_ X Y).hom = _
  rw [e,e,Parity.sign,tensorHom_id,tensorHom_id,← MonoidalPreadditive.add_whiskerRight,
    Parity.even_add_odd,id_whiskerRight,Category.id_comp]

theorem trivial_symmetry :
    (representationSymmetry k (1 : G) (by simp) (by simp)).toBraidedCategory =
      (inferInstance : BraidedCategory (FDRep k G)) := by
  suffices ∀ a b : BraidedCategory (FDRep k G), a.braiding = b.braiding → a = b by
    exact this _ _ (funext fun X => funext fun Y => Iso.ext (trivial_crossing k X Y))
  rintro ⟨a,_⟩ ⟨b,_⟩ h
  change a = b at h
  subst b
  rfl

end CatLib.Tannaka

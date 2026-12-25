/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 11:48:05 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.CofreeAdjunction
public import CatLib.CategoryTheory.Linear.ModuleObjects.Change
public import Mathlib.CategoryTheory.Adjunction.Unique

/-! # When is the regular copower a right adjoint?
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {k K : Type*} [CommRing k] [Ring K] [Algebra k K]
  {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [Linear k C] [Linear k D]

variable (k K) in
/-- Frobenius self-duality of the left regular module over the ground ring. -/
def IsFrobenius : Prop :=
  ∃ e : K ≃ₗ[k] (K →ₗ[k] k), ∀ a b c, e (a*b) c = e b (c*a)

namespace DualFamily
variable (p : DualFamily k K) [HasFiniteBiproducts C] [HasCokernels C]

@[reassoc] theorem ι_shift (X : C) (l : K →ₗ[k] k) (a : K) :
    p.dual.ι X l ≫ p.shift X a =
      p.dual.ι X (l.comp ((Algebra.lmul k K).toLinearMap.flip a)) := by
  apply p.ev_ext
  intro b
  rw [assoc, shift_ev, ι_ev, ι_ev]
  rfl

variable (C) in
/-- A Frobenius pairing identifies induction and coinduction. -/
def freeCofreeIso (e : K ≃ₗ[k] (K →ₗ[k] k)) (he : ∀ a b c, e (a*b) c = e b (c*a)) :
    p.free C ≅ p.cofree C := by
  refine NatIso.ofComponents (fun X =>
    isoOfUnderlying (M := p.freeObj X) (N := p.cofreeObj X) (p.changeIso p.dual e X) ?_) ?_
  · rename_i X
    intro a
    apply p.hom_ext
    intro b
    change _ ≫ p.left X a ≫ p.changeMap p.dual e.toLinearMap X =
      _ ≫ p.changeMap p.dual e.toLinearMap X ≫ p.shift X a
    rw [ι_left_assoc, ι_changeMap, ι_changeMap_assoc, ι_shift]
    exact congrArg (p.dual.ι X) (LinearMap.ext fun c => he a b c)
  · intro X Y f
    exact ext (p.changeMap_natural p.dual e.toLinearMap f)

variable (C) in
theorem right_of_frobenius (h : IsFrobenius k K) :
    Nonempty (forget k K C ⊣ p.free C) := by
  obtain ⟨e, he⟩ := h
  exact ⟨(p.coadjunction C).ofNatIsoRight (p.freeCofreeIso C e he).symm⟩

variable (X : C) (h : Function.Bijective (fun a : k => a • 𝟙 X))
  (i : p.freeObj X ≅ p.cofreeObj X)

/-- Extract self-duality from just one component at a scalar object. -/
def regularDuality : K ≃ₗ[k] (K →ₗ[k] k) :=
  (p.ιEquiv X h).trans ((Linear.homCongr k (Iso.refl X) ((forget k K C).mapIso i)).trans
    (p.dual.ιEquiv X h).symm)

theorem ι_regularity (a : K) :
    p.dual.ι X (p.regularDuality X h i a) = p.ι X a ≫ hom i.hom := by
  change p.dual.ιEquiv X h ((p.dual.ιEquiv X h).symm ((𝟙 X ≫ p.ι X a) ≫ hom i.hom)) = _
  rw [LinearEquiv.apply_symm_apply, id_comp]

include p X h i in
theorem frobenius_of_iso : IsFrobenius k K := by
  refine ⟨p.regularDuality X h i, fun a b => ?_⟩
  suffices p.regularDuality X h i (a*b) = (p.regularDuality X h i b).comp
      ((Algebra.lmul k K).toLinearMap.flip a) from fun c => DFunLike.congr_fun this c
  apply (p.dual.ιEquiv X h).injective
  change p.dual.ι X _ = p.dual.ι X _
  have hi : p.left X a ≫ hom i.hom = hom i.hom ≫ p.shift X a := comm i.hom a
  rw [ι_regularity, ← ι_shift, ι_regularity, ← ι_left, assoc, hi, assoc]

include X h in
/-- The regular copower is right adjoint exactly for Frobenius algebras
as soon as the category has an object with scalar endomorphisms. -/
theorem right_iff_frobenius : Nonempty (forget k K C ⊣ p.free C) ↔ IsFrobenius k K := by
  refine ⟨?_, p.right_of_frobenius C⟩
  rintro ⟨a⟩
  exact p.frobenius_of_iso X h ((a.rightAdjointUniq (p.coadjunction C)).app X)

end DualFamily

end CatLib.ModuleObjects

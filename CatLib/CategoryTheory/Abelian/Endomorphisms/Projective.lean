/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 09:10:51 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Endomorphisms.FreeEntries
public import CatLib.CategoryTheory.Abelian.Endomorphisms.Descent

/-! # Evaluation on a relative projective generator

Davydov, Proposition 1. Write `P = L(R)` for the left adjoint of a
faithful functor `U` applied to the regular module. For functors preserving
the action of modules, `U(L(V))` and `H(L(V))` are copowers by `V`.
Only preservation of colimits by these two composites is used here.
-/

@[expose] public section
noncomputable section
namespace CatLib.Endomorphisms
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

universe u v w
variable {R : Type u} [Ring R] {C D : Type*} [Category* C] [Category.{u} D] [Abelian C] [Abelian D]
  {L : ModuleCat.{u} R ⥤ C} {U : C ⥤ ModuleCat.{u} R} {H J : C ⥤ D}
local notation "M" => ModuleCat.of R R
local notation "P" => CategoryTheory.Functor.obj L (M)

variable (a : L ⊣ U) [L.Additive] [U.Additive] [H.Additive] [J.Additive]
  [PreservesColimitsOfSize.{u,u} (L ⋙ U)]
  [PreservesColimitsOfSize.{u,u} (L ⋙ H)]

/-- Intertwining on the generator suffices for all free objects. -/
theorem compatible_of_regular (t : L ⋙ H ⟶ L ⋙ J)
    (h : ∀ f : (P) ⟶ (P), H.map f ≫ t.app (M) = t.app (M) ≫ J.map f) :
    Compatible a t := by
  apply (compatible_iff a t).mpr
  intro V W f
  apply regular_ext (F := L ⋙ H)
  intro y
  have e (g : (P) ⟶ L.obj W) : H.map g ≫ t.app W = t.app (M) ≫ J.map g := by
    apply free_entry_induction a (fun u => H.map u ≫ t.app W = t.app (M) ≫ J.map u)
    · simp
    · intro x z hx hz
      rw [H.map_add, J.map_add, Preadditive.add_comp, Preadditive.comp_add, hx, hz]
    · intro r x
      have m : H.map (L.map x) ≫ t.app W = t.app (M) ≫ J.map (L.map x) := t.naturality x
      rw [H.map_comp, assoc, m, ← assoc, h, assoc, J.map_comp]
  have m : H.map (L.map y) ≫ t.app V = t.app (M) ≫ J.map (L.map y) := t.naturality y
  change H.map (L.map y) ≫ _ = H.map (L.map y) ≫ _
  rw [← H.map_comp_assoc, e, J.map_comp, ← assoc _ (t.app V), m, assoc]

variable [U.Faithful] [PreservesFiniteColimits H]

omit [U.Additive] [J.Additive] [PreservesColimitsOfSize.{u,u} (L ⋙ U)] in
include a in
/-- Even without preservation of coproducts by `U`, evaluation is faithful. -/
theorem projective_ext {s t : H ⟶ J} (h : s.app (P) = t.app (P)) : s = t := by
  have e : CategoryTheory.Functor.whiskerLeft L s = CategoryTheory.Functor.whiskerLeft L t :=
    regular_natTrans_ext h
  exact ext_left a fun V => NatTrans.congr_app e V

include a in
/-- An arbitrary intertwiner extends uniquely. -/
theorem projective_extension : Extends (P) H J := by
  intro r hr
  have h (f : (M) ⟶ (M)) : (L ⋙ H).map f ≫ r = r ≫ (L ⋙ J).map f :=
    hr (L.map f)
  obtain ⟨t, ht, _⟩ := extends_regular (F := L ⋙ H) (G := L ⋙ J) _ h
  have c : Compatible a t := compatible_of_regular a t (by rw [ht]; exact hr)
  obtain ⟨s, hs, _⟩ := (extension_iff a t).mpr c
  have q := (hs (M)).trans ht
  exact ⟨s, q, fun v hv => projective_ext a (hv.trans q.symm)⟩

variable (k : Type*) [CommRing k] [Linear k D] (H)

/-- The isomorphism of algebras acts by evaluation. -/
def projectiveEquiv : End H ≃ₐ[k] commutant k H (P) :=
  ofExtension k H (P) (projective_extension a)

@[simp]
theorem projectiveEquiv_apply (t : End H) :
    (projectiveEquiv H a k t).val.asHom = t.asHom.app (P) := rfl

end CatLib.Endomorphisms

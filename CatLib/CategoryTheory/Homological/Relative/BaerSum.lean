/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 02:56:29 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Relative.BaerDiagram

/-! # The Baer sum and scalar multiplication on extension classes
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
universe u v
variable {C : Type u} [Category.{v} C] {D : Type*} [Category* D] [Abelian C]
  {U : C ⥤ D} {W W' X X' Y Y' Z Z' : C} {m n : ℕ}
open Bar Augmented
variable {L : D ⥤ C} (a : L ⊣ U) [Preadditive D] [U.Additive] [U.Faithful]
  [U.PreservesMonomorphisms] [U.PreservesEpimorphisms]
  (k : Type*) [CommRing k] [Linear k C]
local notation "R" => augmented (Adjunction.counit a)
local notation "res" => resolution a
local notation "H" => fun V N i => CatLib.Bar.relativeExt a V k N i
local notation "pc" => precompClass (Adjunction.counit a) k
attribute [local instance] Abelian.hasFiniteBiproducts
namespace ExtensionPath

theorem eta_post {S : ExtensionPath U W Z n} {T : ExtensionPath U W' Z n} {f : W ⟶ W'}
    (h : Maps f S T (𝟙 _)) : (R Z).postClass k f (n+1) (S.eta a k) = T.eta a k := by
  have e := act_natural a k (res Z) h 0 (identityClass k (R Z))
  rw [postClass_id, LinearMap.id_apply] at e
  rw [← S.act_id a k, ← T.act_id a k, post_regrade, e]

omit [Preadditive D] [U.Additive] [U.Faithful] [U.PreservesMonomorphisms]
  [U.PreservesEpimorphisms] in
theorem post_add {P : Augmented C} (f g : W ⟶ W') (x : (P.complex k W).homology n) :
    P.postClass k (f+g) n x = P.postClass k f n x + P.postClass k g n x := by
  obtain ⟨t, rfl⟩ := P.classOf_surjective k W n x
  rw [postClass_apply, postClass_apply, postClass_apply, ← map_add]
  exact congrArg _ (Subtype.ext (Preadditive.comp_add _ _ _ t.val f g))

omit [Preadditive D] [U.Additive] [U.Faithful] [U.PreservesMonomorphisms]
  [U.PreservesEpimorphisms] in
theorem post_smul {P : Augmented C} (c : k) (f : W ⟶ W') (x : (P.complex k W).homology n) :
    P.postClass k (c • f) n x = c • P.postClass k f n x := by
  obtain ⟨t, rfl⟩ := P.classOf_surjective k W n x
  rw [postClass_apply, postClass_apply, ← map_smul]
  exact congrArg _ (Subtype.ext (Linear.comp_smul _ _ _ t.val c f))

/-- Any diagram computing the Baer sum gives ordinary addition. -/
theorem Baer.eta {S T A : ExtensionPath U W Z n} (h : Baer S T A) :
    A.eta a k = S.eta a k + T.eta a k := by
  obtain ⟨B, f, g, h⟩ := h
  rw [← eta_post a k h, post_add, eta_post a k f, eta_post a k g]

/-- Scalar action by changing the left endpoint. -/
theorem eta_smul {S T : ExtensionPath U W Z n} (c : k) (d : Maps (c • 𝟙 W) S T (𝟙 _)) :
    T.eta a k = c • S.eta a k := by
  rw [← eta_post a k d, post_smul, postClass_id, LinearMap.id_apply]

end ExtensionPath

end CatLib

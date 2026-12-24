/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 03:47:18 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Relative.AbsoluteConnecting
public import CatLib.CategoryTheory.Homological.Relative.PathComparison
public import CatLib.CategoryTheory.Homological.Relative.CentralClass

/-! # Forgetting allowability preserves Yoneda products

Any nonempty allowable path gives the ordinary extension obtained by
splicing the very same short exact sequences.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
universe u v w
variable {C : Type u} [Category.{v} C] {D : Type*} [Category* D] [Abelian C]
  {U : C ⥤ D} {W W' X X' Y Y' Z Z' : C} {m n : ℕ}
open Bar Augmented
variable {L : D ⥤ C} (a : L ⊣ U) [Preadditive D] [U.Additive] [U.Faithful]
  [U.PreservesMonomorphisms] [U.PreservesEpimorphisms]
  (k : Type*) [CommRing k] [Linear k C] [HasExt.{w} C]
local notation "R" => augmented (Adjunction.counit a)
local notation "res" => resolution a
local notation "H" => fun V N i => CatLib.Bar.relativeExt a V k N i
variable {P : Augmented C} (r : P.Resolves U)
local notation "Coh" => fun V i => HomologicalComplex.homology (P.complex k V) i
open Abelian

open Augmented.Resolves

omit [Preadditive D] [U.Additive] [U.Faithful] [U.PreservesMonomorphisms]
    [U.PreservesEpimorphisms] in
theorem Augmented.Resolves.absolute_regrade_comp {i j : ℕ} (e : i = j)
    (v : Coh W i) (x : Ext (P.obj 0) Z m) (y : Ext Z W n) (h : m+n = i)
    (hv : r.absolute k W i v = x.comp y h) :
    r.absolute k W j (regrade k P W e v) = x.comp y (h.trans e) := by
  subst j
  exact hv

omit [Preadditive D] [U.Additive] [U.Faithful] [U.PreservesMonomorphisms]
    [U.PreservesEpimorphisms] in
theorem Augmented.Resolves.absolute_identity :
    r.absolute k (P.obj 0) 0 (identityClass k P) = Ext.mk₀ (𝟙 (P.obj 0)) := by
  rw [← zeroClass_id, absolute_zeroClass]

namespace ExtensionPath

/-- The ordinary Yoneda class of an allowable path. -/
def ordinary : {Z : C} → {n : ℕ} → ExtensionPath U W Z n → Ext.{w} Z W (n+1)
  | _, 0, .one S => S.seq.exact.extClass
  | _, n+1, .snoc S T => T.seq.exact.extClass.comp (ordinary S) (Nat.one_add (n+1))

theorem absolute_act (S : ExtensionPath U W Z n) (m : ℕ) (x : Coh Z m) :
    r.absolute k W (m+(n+1)) (S.act a k r m x) =
      (r.absolute k Z m x).comp S.ordinary rfl := by
  induction S generalizing m with
  | one S => rw [act_one, AllowableExact.absolute_postConnect, ordinary]
  | @snoc X Z n S T ih =>
    rw [act_snoc, ordinary]
    refine absolute_regrade_comp k r _ _ _ _ ?_ ?_
    · omega
    rw [ih, AllowableExact.absolute_postConnect]
    exact Ext.comp_assoc _ _ _ rfl (Nat.one_add _) rfl

theorem absolute_eta (S : ExtensionPath U W Z n) :
    (res Z).absolute k W (n+1) (S.eta a k) = S.ordinary := by
  have h := absolute_regrade_comp k (res Z) (Nat.zero_add (n+1)) _ _ _ _
    (S.absolute_act a k (res Z) 0 (identityClass k (R Z)))
  have e : (res Z).absolute k Z 0 (identityClass k (R Z)) = Ext.mk₀ (𝟙 Z) :=
    absolute_identity k (res Z)
  rw [S.act_id a k, e] at h
  exact h.trans (Ext.mk₀_id_comp S.ordinary)

end ExtensionPath

omit [Preadditive D] [U.Additive] [U.Faithful] [U.PreservesMonomorphisms]
    [U.PreservesEpimorphisms] in
theorem Augmented.Resolves.absolute_postClass (f : Z ⟶ W) (x : Coh Z m) :
    r.absolute k W m (P.postClass k f m x) =
      (r.absolute k Z m x).comp (Ext.mk₀ f) (add_zero m) := by
  obtain ⟨g, rfl⟩ := r.syzygyClass_surjective k Z m x
  have e : P.postClass k f m (P.syzygyClass k Z m g) = P.syzygyClass k W m (g ≫ f) := by
    rw [syzygyClass_apply, postClass_apply, syzygyClass_apply]
    exact congrArg _ (Subtype.ext (assoc (P.project m) g f))
  rw [e, absolute_syzygyClass, absolute_syzygyClass,
    Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀]

theorem Augmented.Resolves.absolute_yoneda (x : Coh Z m) (y : H Z W n) :
    r.absolute k W (m+n) (yoneda k r (res Z) x y) =
      (r.absolute k Z m x).comp ((res Z).absolute k W n y) rfl := by
  cases n with
  | zero =>
    obtain ⟨f, rfl⟩ := (zeroClass_bijective k (res Z) W).surjective y
    rw [yoneda_zeroClass, absolute_zeroClass]
    exact r.absolute_postClass k f x
  | succ n =>
    obtain ⟨S, rfl⟩ := ExtensionPath.eta_surjective a k y
    rw [ExtensionPath.absolute_eta]
    exact S.absolute_act a k r m x

end CatLib

/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 03:34:12 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Relative.PostExact

/-! # Anticommutativity of the connecting maps of an allowable grid

Lift a cocycle through the two bottom projections, then subtract the
lift through the left-hand column. Its differential produces the
minus sign. No tensor product or special resolution is needed.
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
variable {P : Augmented C} (r : P.Resolves U)
local notation "Ext" => fun V i => HomologicalComplex.homology (P.complex k V) i

namespace AllowableExact

variable {A₀ A₁ A₂ B₀ B₁ B₂ C₀ C₁ C₂ : C}
  {i : A₀ ⟶ A₁} {q : A₁ ⟶ A₂} {j : B₀ ⟶ B₁} {s : B₁ ⟶ B₂}
  {l : C₀ ⟶ C₁} {t : C₁ ⟶ C₂}
  {u : A₀ ⟶ B₀} {p : B₀ ⟶ C₀} {v : A₁ ⟶ B₁} {b : B₁ ⟶ C₁}
  {w : A₂ ⟶ B₂} {c : B₂ ⟶ C₂}

theorem post_anticommute
    (top : AllowableExact U i q) (mid : AllowableExact U j s) (bot : AllowableExact U l t)
    (left : AllowableExact U u p) (center : AllowableExact U v b) (right : AllowableExact U w c)
    (tl : i ≫ v = u ≫ j) (tr : q ≫ w = v ≫ s)
    (bl : j ≫ b = p ≫ l) (br : s ≫ c = b ≫ t) (x : Ext C₂ n) :
    left.postConnect a k r (n+1) (bot.postConnect a k r n x) =
      -top.postConnect a k r (n+1) (right.postConnect a k r n x) := by
  obtain ⟨f, rfl⟩ := P.classOf_surjective k C₂ n x
  obtain ⟨h, f₁, ht, hl, he⟩ := bot.exists_postConnect a k r n f
  obtain ⟨d, f₂, dp, fu, de⟩ := left.exists_postConnect a k r (n+1) f₁
  let := center.split
  let := center.mono
  obtain ⟨e, eb⟩ := r.projective n b h
  have hv : (P.d (n+1) ≫ e - d ≫ j) ≫ b = 0 := by
    rw [Preadditive.sub_comp, assoc, assoc, bl, ← assoc d, dp, hl, eb, sub_self]
  let z := center.lift _ hv
  have zv : z ≫ v = P.d (n+1) ≫ e - d ≫ j := center.lift_i _ _
  have dz : (-f₂.val) ≫ i = P.d (n+2) ≫ z := by
    rw [← cancel_mono v, assoc, assoc, zv, Preadditive.comp_sub, ← assoc (P.d (n+2)) (P.d (n+1)),
      P.square, zero_comp, zero_sub, tl, Preadditive.neg_comp, ← assoc, fu, assoc]
  let g : P.cocycles k A₂ (n+1) := ⟨z ≫ q, by
    change P.d (n+2) ≫ z ≫ q = 0
    rw [← assoc, ← dz, assoc, top.zero, comp_zero]⟩
  have e₁ : (e ≫ s) ≫ c = f.val := by rw [assoc, br, ← assoc, eb, ht]
  have e₂ : g.val ≫ w = P.d (n+1) ≫ e ≫ s := by
    change (z ≫ q) ≫ w = _
    rw [assoc, tr, ← assoc, zv, Preadditive.sub_comp, assoc d, mid.zero, comp_zero, sub_zero, assoc]
  rw [he, de, right.postConnect_class a k r n f (e ≫ s) e₁ g e₂,
    top.postConnect_class a k r (n+1) g z rfl (-f₂) dz, map_neg, neg_neg]

end AllowableExact

end CatLib

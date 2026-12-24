/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 02:50:30 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Relative.YonedaExtension
public import CatLib.CategoryTheory.Homological.Bar.DimensionShift

/-! # Change of endpoints in Yoneda extensions

The existence of lifts is stated with the corresponding maps of
short exact sequences, without any choices of pullback or pushout models.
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

namespace RelativeExtension

/-- The class of an allowable short exact sequence. -/
def eta (S : RelativeExtension U W Z) : H Z W 1 := S.seq.extensionClass a k

theorem eta_surjective : Function.Surjective (eta a k (U := U) (Z := Z) (W := W)) := by
  intro x
  obtain ⟨Y, i, q, h, he⟩ := AllowableExact.exists_extensionClass a k x
  exact ⟨⟨Y, i, q, h⟩, he⟩

omit [U.PreservesMonomorphisms] [U.PreservesEpimorphisms] in
theorem maps_iff (S : RelativeExtension U W Z) (T : RelativeExtension U W' Z')
    (f : W ⟶ W') (g : Z ⟶ Z') :
    S.Maps T f g ↔ pc W' g 1 (T.eta a k) = (R Z).postClass k f 1 (S.eta a k) :=
  S.seq.diagram_iff_class a k T.seq f g

omit [U.PreservesMonomorphisms] [U.PreservesEpimorphisms] in
theorem maps_id_iff (S T : RelativeExtension U W Z) :
    S.Maps T (𝟙 _) (𝟙 _) ↔ S.eta a k = T.eta a k := by
  rw [maps_iff a k, AllowableExact.precompClass_id, postClass_id, LinearMap.id_apply,
    LinearMap.id_apply, eq_comm]

include a k in
theorem pull (S : RelativeExtension U W Z) (g : Z' ⟶ Z) :
    ∃ T : RelativeExtension U W Z', T.Maps S (𝟙 _) g := by
  obtain ⟨T, e⟩ := eta_surjective a k (pc W g 1 (S.eta a k))
  exact ⟨T, (maps_iff a k _ _ _ _).mpr (by rw [postClass_id, LinearMap.id_apply, e])⟩

include a k in
theorem push (S : RelativeExtension U W Z) (f : W ⟶ W') :
    ∃ T : RelativeExtension U W' Z, S.Maps T f (𝟙 _) := by
  obtain ⟨T, e⟩ := eta_surjective a k ((R Z).postClass k f 1 (S.eta a k))
  exact ⟨T, (maps_iff a k _ _ _ _).mpr (by
    rw [AllowableExact.precompClass_id, LinearMap.id_apply, e])⟩

variable {P : Augmented C} (r : P.Resolves U) (m : ℕ)

/-- The connecting operator intertwines maps of allowable extensions. -/
theorem post_naturality {S : RelativeExtension U W Z} {T : RelativeExtension U W' Z'}
    {f : W ⟶ W'} {g : Z ⟶ Z'} (d : S.Maps T f g) (x : (P.complex k Z).homology m) :
    P.postClass k f (m+1) (S.seq.postConnect a k r m x) =
      T.seq.postConnect a k r m (P.postClass k g m x) := by
  obtain ⟨u, hi, hq⟩ := d
  obtain ⟨t, rfl⟩ := P.classOf_surjective k Z m x
  obtain ⟨b, y, hb, hy, e⟩ := S.seq.exists_postConnect a k r m t
  rw [e, postClass_apply, postClass_apply]
  symm
  refine T.seq.postConnect_class a k r m _ (b ≫ u) ?_ _ ?_
  · rw [assoc, hq, ← assoc, hb]
    rfl
  · change (y.val ≫ f) ≫ T.i = _
    rw [assoc, ← hi, ← assoc, hy, assoc]

end RelativeExtension

end CatLib

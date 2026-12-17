/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 00:33:27 +08:00
-/
module

public import Mathlib.CategoryTheory.Idempotents.FunctorExtension
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.CategoryTheory.Retract

/-! # Extension along a fully faithful functor dense up to retracts

Suppose every object of `B` is a retract of some `J(a)`. Precomposition
with `J` then detects equality of natural transformations. For fully faithful
`J` every transformation on `A` extends, and a functor `F : A ⥤ E` extends
when idempotents in `E` split. The construction factors `B` through the
Karoubi envelope of `A` and uses its universal property. Additivity and
linearity can each be checked after restriction. No abelian or additive
completion hypothesis on `A` is needed.
-/

@[expose] public section
noncomputable section
namespace CatLib.RetractExtension
open CategoryTheory CategoryTheory.Functor CategoryTheory.Idempotents
set_option backward.isDefEq.respectTransparency false
variable {A B E : Type*} [Category* A] [Category* B] [Category* E]
  (J : A ⥤ B) (ff : J.FullyFaithful) (dense : ∀ X, ∃ a, Nonempty (Retract X (J.obj a)))

/-- A chosen source object for a retract presentation of `X`. -/
def source (X : B) : A := (dense X).choose

/-- The presentation `X ↪ J(a) ↠ X`. -/
def presentation (X : B) : Retract X (J.obj (source J dense X)) :=
  (dense X).choose_spec.some

local notation "a" => source J dense
local notation "r" => presentation J dense

include dense in
/-- Agreement on the image implies agreement everywhere, even without fullness. -/
theorem hom_ext {G H : B ⥤ E} {α β : G ⟶ H}
    (h : ∀ x, α.app (J.obj x) = β.app (J.obj x)) : α = β := by
  ext X
  obtain ⟨x,⟨t⟩⟩ := dense X
  apply (cancel_mono (H.map t.i)).mp
  rw [← α.naturality, ← β.naturality, h]

section Transformations
variable {G H : B ⥤ E} (α : J ⋙ G ⟶ J ⋙ H)

include ff in
@[reassoc]
theorem naturality {x y : A} (f : J.obj x ⟶ J.obj y) :
    G.map f ≫ α.app y = α.app x ≫ H.map f := by
  simpa only [Functor.comp_map, ff.map_preimage] using α.naturality (ff.preimage f)

include ff in
/-- On a retract `X ↪ J(a) ↠ X`, extend the component by `G(i) ≫ α(a) ≫ H(r)`. -/
def extendNat : G ⟶ H where
  app X := G.map ((r) X).i ≫ α.app ((a) X) ≫ H.map ((r) X).r
  naturality X Y f := by
    have t := naturality J ff α (((r) X).r ≫ f ≫ ((r) Y).i)
    have e := congrArg (fun u => G.map ((r) X).i ≫ u ≫ H.map ((r) Y).r) t
    simpa only [Functor.map_comp, Category.assoc, ← Functor.map_comp_assoc,
      ← Functor.map_comp, Retract.retract_assoc, Retract.retract, Category.comp_id] using e

@[simp] theorem extendNat_app (x : A) : (extendNat J ff dense α).app (J.obj x) = α.app x := by
  change G.map ((r) (J.obj x)).i ≫ α.app _ ≫ H.map ((r) (J.obj x)).r = _
  rw [naturality_assoc J ff α, ← H.map_comp, Retract.retract, H.map_id, Category.comp_id]

@[simp] theorem whiskerLeft_extendNat : whiskerLeft J (extendNat J ff dense α) = α := by
  ext x
  exact extendNat_app J ff dense α x

include ff dense in
/-- Extension is unique among transformations with the prescribed restriction. -/
theorem existsUnique_natTrans : ∃! β : G ⟶ H, whiskerLeft J β = α := by
  refine ⟨extendNat J ff dense α, whiskerLeft_extendNat J ff dense α, ?_⟩
  intro β h
  apply hom_ext J dense
  intro x
  rw [extendNat_app]
  exact NatTrans.congr_app h x

end Transformations

include ff dense in
/-- Restriction on ordinary functor categories is fully faithful. -/
def fullyFaithful (E : Type*) [Category* E] : ((whiskeringLeft A B E).obj J).FullyFaithful where
  preimage := extendNat J ff dense
  map_preimage := whiskerLeft_extendNat J ff dense
  preimage_map β := hom_ext J dense fun x => extendNat_app J ff dense (whiskerLeft J β) x

/-- The matrix of `f : X ⟶ Y` on chosen retract presentations. -/
def lift {X Y : B} (f : X ⟶ Y) : (a) X ⟶ (a) Y :=
  ff.preimage (((r) X).r ≫ f ≫ ((r) Y).i)

@[simp] theorem map_lift {X Y : B} (f : X ⟶ Y) :
    J.map (lift J ff dense f) = ((r) X).r ≫ f ≫ ((r) Y).i := ff.map_preimage _

theorem lift_comp {X Y Z : B} (f : X ⟶ Y) (g : Y ⟶ Z) :
    lift J ff dense (f ≫ g) = lift J ff dense f ≫ lift J ff dense g := by
  apply ff.map_injective
  simp [Category.assoc]

/-- Send `X` to the formal summand cut out by its retract projector in `A`. -/
def formal : B ⥤ Karoubi A where
  obj X := ⟨(a) X, lift J ff dense (𝟙 X), by rw [← lift_comp, Category.id_comp]⟩
  map {X Y} f := ⟨lift J ff dense f, by
    change lift J ff dense (𝟙 X) ≫ lift J ff dense f ≫ lift J ff dense (𝟙 Y) = _
    rw [← lift_comp, ← lift_comp, Category.id_comp, Category.comp_id]⟩
  map_id _ := rfl
  map_comp f g := Karoubi.hom_ext _ _ (lift_comp J ff dense f g)

/-- The formal summand attached to `J(x)` is canonically isomorphic to `x` in
the Karoubi envelope. -/
def formalIso : J ⋙ formal J ff dense ≅ toKaroubi A :=
  NatIso.ofComponents (fun x => {
    hom := ⟨ff.preimage ((r) (J.obj x)).r, by
      apply ff.map_injective
      change J.map (lift J ff dense (𝟙 (J.obj x)) ≫ ff.preimage ((r) (J.obj x)).r ≫ 𝟙 x) = _
      simp⟩
    inv := ⟨ff.preimage ((r) (J.obj x)).i, by
      apply ff.map_injective
      change J.map (𝟙 x ≫ ff.preimage ((r) (J.obj x)).i ≫ lift J ff dense (𝟙 (J.obj x))) = _
      simp⟩
    hom_inv_id := by
      apply Karoubi.hom_ext
      apply ff.map_injective
      change J.map (ff.preimage ((r) (J.obj x)).r ≫ ff.preimage ((r) (J.obj x)).i) =
        J.map (lift J ff dense (𝟙 (J.obj x)))
      simp
    inv_hom_id := by
      apply Karoubi.hom_ext
      apply ff.map_injective
      change J.map (ff.preimage ((r) (J.obj x)).i ≫ ff.preimage ((r) (J.obj x)).r) = J.map (𝟙 x)
      simp }) (by
    intro x y f
    apply Karoubi.hom_ext
    apply ff.map_injective
    change J.map (lift J ff dense (J.map f) ≫ ff.preimage ((r) (J.obj y)).r) =
      J.map (ff.preimage ((r) (J.obj x)).r ≫ f)
    simp [Category.assoc])

section Extension
variable [IsIdempotentComplete E] (F : A ⥤ E)

/-- Extend a functor to all retracts using the universal property of `Karoubi A`. -/
def extend : B ⥤ E := formal J ff dense ⋙
  ((whiskeringLeft A (Karoubi A) E).obj (toKaroubi A)).asEquivalence.inverse.obj F

/-- Restricting the extension to the image of `J` recovers `F`. -/
def iso : J ⋙ extend J ff dense F ≅ F :=
  (Functor.associator _ _ _).symm ≪≫ isoWhiskerRight (formalIso J ff dense) _ ≪≫
    ((whiskeringLeft A (Karoubi A) E).obj (toKaroubi A)).asEquivalence.counitIso.app F

include ff dense in
/-- Restriction to the full subcategory is an equivalence for any
idempotent-complete target. -/
def equivalence (E : Type*) [Category* E] [IsIdempotentComplete E] : (B ⥤ E) ≌ (A ⥤ E) := by
  let T := (whiskeringLeft A B E).obj J
  letI : T.IsEquivalence := {
    faithful := (fullyFaithful J ff dense E).faithful
    full := (fullyFaithful J ff dense E).full
    essSurj := ⟨fun H => ⟨extend J ff dense H, ⟨iso J ff dense H⟩⟩⟩ }
  exact T.asEquivalence

end Extension

/-- Compute `G(f)` from the morphism on the two retract generators. -/
theorem map_eq (G : B ⥤ E) {X Y : B} (f : X ⟶ Y) :
    G.map f = G.map ((r) X).i ≫ (J ⋙ G).map (lift J ff dense f) ≫ G.map ((r) Y).r := by
  rw [Functor.comp_map, map_lift, ← G.map_comp, ← G.map_comp]
  simp [Category.assoc]

section Linear
variable [Preadditive A] [Preadditive B] [Preadditive E]

include ff dense in
/-- Additivity can be checked on the retract generators. -/
theorem additive_of_restrict [J.Additive] (G : B ⥤ E) [(J ⋙ G).Additive] : G.Additive where
  map_add {X Y f g} := by
    have h : lift J ff dense (f + g) = lift J ff dense f + lift J ff dense g := by
      apply ff.map_injective
      simp [Preadditive.add_comp, Preadditive.comp_add]
    rw [map_eq J ff dense G (f + g), map_eq J ff dense G f, map_eq J ff dense G g, h,
      (J ⋙ G).map_add, Preadditive.add_comp, Preadditive.comp_add]

instance [J.Additive] [IsIdempotentComplete E] (F : A ⥤ E) [F.Additive] :
    (extend J ff dense F).Additive := by
  let := Functor.additive_of_iso (iso J ff dense F).symm
  exact additive_of_restrict J ff dense _

variable (k : Type*) [Semiring k] [Linear k A] [Linear k B] [Linear k E]

include ff dense in
/-- Linearity can be checked on the retract generators. -/
theorem linear_of_restrict [J.Linear k] (G : B ⥤ E) [(J ⋙ G).Linear k] : G.Linear k where
  map_smul f c := by
    have h : lift J ff dense (c • f) = c • lift J ff dense f := by
      apply ff.map_injective
      simp [Linear.smul_comp, Linear.comp_smul]
    rw [map_eq J ff dense G (c • f), map_eq J ff dense G f, h, (J ⋙ G).map_smul,
      Linear.smul_comp, Linear.comp_smul]

instance [J.Linear k] [IsIdempotentComplete E] (F : A ⥤ E) [F.Linear k] :
    (extend J ff dense F).Linear k := by
  let := Functor.linear_of_iso k (iso J ff dense F).symm
  exact linear_of_restrict J ff dense k _

end Linear
end CatLib.RetractExtension

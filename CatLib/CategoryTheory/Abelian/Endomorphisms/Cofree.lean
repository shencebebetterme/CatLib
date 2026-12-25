/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 09:11:40 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Endomorphisms.Regular
public import CatLib.CategoryTheory.Abelian.Endomorphisms.Descent

/-! # Extension from a relative cogenerator

For the dual statement in Davydov, Proposition 1, the remaining check
is a single square with the unit at `P = L(R)`. This tests the coaction
itself, before applying any functional to its module coefficient.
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

variable (b : U ⊣ L) [U.Faithful] [L.Additive] [H.Additive] [J.Additive]
  [PreservesColimitsOfSize.{u,u} (L ⋙ H)] [PreservesFiniteLimits J]

omit [J.Additive] in
include b in
theorem injective_ext {s t : H ⟶ J} (h : s.app (P) = t.app (P)) : s = t := by
  have e : CategoryTheory.Functor.whiskerLeft L s = CategoryTheory.Functor.whiskerLeft L t :=
    regular_natTrans_ext h
  exact ext_right b fun V => NatTrans.congr_app e V

/-- Extending from the cofree objects is equivalent to respecting
the coaction of the one relative cogenerator. -/
theorem cofree_iff (t : L ⋙ H ⟶ L ⋙ J) :
    (∃! s : H ⟶ J, ∀ V, s.app (L.obj V) = t.app V) ↔
      H.map (b.unit.app (P)) ≫ t.app (U.obj (P)) = t.app (M) ≫ J.map (b.unit.app (P)) := by
  rw [coextension_iff b]
  refine ⟨fun h => h (M), ?_⟩
  intro e V
  apply regular_ext (F := L ⋙ H)
  intro x
  let y := L.map x
  let z := U.map y
  have f : y ≫ b.unit.app (L.obj V) = b.unit.app (P) ≫ L.map z := b.unit.naturality y
  have h : H.map y ≫ t.app V = t.app (M) ≫ J.map y := t.naturality x
  have m : H.map (L.map z) ≫ t.app (U.obj (L.obj V)) =
      t.app (U.obj (P)) ≫ J.map (L.map z) := t.naturality z
  change H.map y ≫ _ = H.map y ≫ _
  erw [← H.map_comp_assoc, f, H.map_comp, assoc, m, ← assoc, e, assoc, ← J.map_comp,
    ← f, J.map_comp, ← assoc (H.map y), h, assoc]

theorem cofree_entry_iff (r : H.obj (P) ⟶ J.obj (P)) :
    (∃! s : H ⟶ J, s.app (P) = r) ↔
      ∃ t : L ⋙ H ⟶ L ⋙ J, t.app (M) = r ∧
        H.map (b.unit.app (P)) ≫ t.app (U.obj (P)) = r ≫ J.map (b.unit.app (P)) := by
  constructor
  · rintro ⟨s, rfl, _⟩
    exact ⟨CategoryTheory.Functor.whiskerLeft L s, rfl, s.naturality _⟩
  · rintro ⟨t, rfl, h⟩
    obtain ⟨s, hs, _⟩ := (cofree_iff b t).mpr h
    exact ⟨s, hs _, fun v hv => injective_ext b (hv.trans (hs _).symm)⟩

/-- Functionals on a module detect maps into the copower after applying
a functor. The condition is automatic for finite projective modules. -/
def Detects (G : ModuleCat.{u} R ⥤ D) (V : ModuleCat.{u} R) : Prop :=
  ∀ ⦃Y : D⦄ (f g : Y ⟶ G.obj V), (∀ x : V ⟶ (M), f ≫ G.map x = g ≫ G.map x) → f = g

include b in
/-- Under detection at the one coefficient module `U(P)`, every
intertwiner respects the coaction. -/
theorem injective_extension (d : Detects (L ⋙ J) (U.obj (P))) :
    Extends (P) H J := by
  intro r hr
  have h (f : (M) ⟶ (M)) : (L ⋙ H).map f ≫ r = r ≫ (L ⋙ J).map f :=
    hr (L.map f)
  obtain ⟨t, ht, _⟩ := extends_regular (F := L ⋙ H) (G := L ⋙ J) _ h
  apply (cofree_entry_iff b _).mpr
  refine ⟨t, ht, d _ _ fun x => ?_⟩
  have q : t.app (U.obj (P)) ≫ J.map (L.map x) = H.map (L.map x) ≫ r := by
    rw [← ht]
    exact (t.naturality x).symm
  simp only [CategoryTheory.Functor.comp_map, assoc]
  erw [q, ← H.map_comp_assoc, ← J.map_comp, hr]

variable (k : Type*) [CommRing k] [Linear k D] (H) [PreservesFiniteLimits H]

def injectiveEquiv (d : Detects (L ⋙ H) (U.obj (P))) : End H ≃ₐ[k] commutant k H (P) :=
  ofExtension k H (P) (injective_extension b d)

@[simp]
theorem injectiveEquiv_apply (d : Detects (L ⋙ H) (U.obj (P))) (t : End H) :
    (injectiveEquiv H b k d t).val.asHom = t.asHom.app (P) := rfl

end CatLib.Endomorphisms

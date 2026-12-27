/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 13:59:51 +08:00
-/
module

public import CatLib.FusionCategory.Center.IdentityAutTransport
public import CatLib.FusionCategory.Morita.TranslationDifference
public import CatLib.CategoryTheory.Abelian.SimpleComponents
public import CatLib.TensorCategory.Center.Factorization.Properties

/-! # Comparing monoidal functors on the two sections of the center

In a nondegenerate braided fusion category, every simple of the center
is a tensor product of positive and negative lifts. A character on one
section extends by the monodromy of a lifted invertible object, which
is trivial on the opposite section. This allows a monoidal comparison
to be adjusted independently on the two sections.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory
namespace CatLib.FusionCenter
open TensorIdentityAut

attribute [local instance] Abelian.hasFiniteBiproducts centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

section
variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
local notation "P" => Center.ofBraided C
local notation "N" => reverseBraided (A := C)

/-- A monodromy character is trivial on any object centralizing its source. -/
theorem ofInvertible_app_of_centralizes {X Y : C} (hx : IsTensorInvertible X)
    (h : Centralizes X Y) : (ofInvertible hx).app Y = 𝟙 _ := by
  let := hx.isEquivalence_tensorLeft
  apply (tensorLeft X).map_injective
  exact (ofInvertible_spec hx Y).trans (h.trans (whiskerLeft_id _ _).symm)

/-- The negative section inverts monodromy. -/
theorem reverse_ofInvertible_app {X : C} (hx : IsTensorInvertible X) (Y : C) :
    (ofInvertible (hx.map N)).app ((N).obj Y) = (N).map (((ofInvertible hx)⁻¹).app Y) := by
  let := (hx.map N).isEquivalence_tensorLeft
  apply (tensorLeft ((N).obj X)).map_injective
  change (N).obj X ◁ _ = (N).obj X ◁ _
  rw [ofInvertible_spec]
  apply (Center.forget C).map_injective
  change (β_ Y X).inv ≫ (β_ X Y).inv = X ◁ ((ofInvertible hx)⁻¹).app Y
  apply (cancel_epi (X ◁ (ofInvertible hx).app Y)).mp
  rw [← whiskerLeft_comp, app_inv, whiskerLeft_id, ofInvertible_spec]
  simp [doubleBraiding]

end

variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type*} [Category* C] [BraidedFusionCategory k C]
  (nd : IsMugerNondegenerate C)
local notation "P" => Center.ofBraided C
local notation "N" => reverseBraided (A := C)

include k nd in
/-- Characters of the center are determined on the two braided sections. -/
theorem tensorIdentityAut_ext_sections {s t : TensorIdentityAut (Center C)}
    (hp : ∀ X, s.app ((P).obj X) = t.app ((P).obj X))
    (hn : ∀ X, s.app ((N).obj X) = t.app ((N).obj X)) : s = t := by
  let := fusionCategory_center k C
  apply TensorIdentityAut.ext
  intro Z
  apply hom_ext_from_simple k
  intro i f
  obtain ⟨a,b,⟨e⟩⟩ := exists_pair_iso k nd i.rep
  apply (cancel_epi e.hom).mp
  rw [s.naturality, t.naturality, ← Category.assoc, ← Category.assoc,
    s.naturality, t.naturality, app_tensor, app_tensor, hp, hn]

include k nd in
/-- The characters on the two braided sections extend independently. -/
theorem existsUnique_tensorIdentityAut_of_sections (s t : TensorIdentityAut C) :
    ∃! r : TensorIdentityAut (Center C),
      (∀ X, r.app ((P).obj X) = (P).map (s.app X)) ∧
        (∀ X, r.app ((N).obj X) = (N).map (t.app X)) := by
  obtain ⟨x, hx⟩ := monodromyHom_surjective k nd s
  obtain ⟨y, hy⟩ := monodromyHom_surjective k nd t⁻¹
  let i := invertibleRepresentative x
  let j := invertibleRepresentative y
  change ofInvertible i = s at hx
  change ofInvertible j = t⁻¹ at hy
  let r := ofInvertible (i.map P) * ofInvertible (j.map N)
  have p (X : C) : r.app ((P).obj X) = (P).map (s.app X) := by
    unfold r
    rw [mul_app, ofInvertible_app_of_centralizes (j.map N)
      (TensorCategory.Center.centralize_ofBraided_ofReverseBraided X _).symm,
      Category.comp_id, ofInvertible_map_app P i, hx]
  have n (X : C) : r.app ((N).obj X) = (N).map (t.app X) := by
    unfold r
    rw [mul_app, ofInvertible_app_of_centralizes (i.map P)
      (TensorCategory.Center.centralize_ofBraided_ofReverseBraided _ X),
      Category.id_comp, reverse_ofInvertible_app j, hy, inv_inv]
  exact ⟨r, ⟨p, n⟩, fun _ h => tensorIdentityAut_ext_sections k nd
    (fun X => (h.1 X).trans (p X).symm) (fun X => (h.2 X).trans (n X).symm)⟩


variable {D : Type*} [Category* D] [MonoidalCategory D]
  {F G : Center C ⥤ D} [F.Monoidal] [G.Monoidal] [F.Full] [F.Faithful]

include k nd in
/-- Given an initial comparison between fully faithful monoidal functors,
there is a unique monoidal comparison realizing any prescribed pair of
monoidal identifications on the two center sections. -/
theorem existsUnique_iso_of_sections
    (v₀ : F ≅ G) [v₀.hom.IsMonoidal]
    (a : P ⋙ F ≅ P ⋙ G) [a.hom.IsMonoidal]
    (b : N ⋙ F ≅ N ⋙ G) [b.hom.IsMonoidal] :
    ∃! v : F ≅ G, v.hom.IsMonoidal ∧
      (∀ X, v.hom.app ((P).obj X) = a.hom.app X) ∧
      (∀ X, v.hom.app ((N).obj X) = b.hom.app X) := by
  let : (Functor.isoWhiskerLeft P v₀).hom.IsMonoidal :=
    inferInstanceAs (Functor.whiskerLeft P v₀.hom).IsMonoidal
  let : (Functor.isoWhiskerLeft N v₀).hom.IsMonoidal :=
    inferInstanceAs (Functor.whiskerLeft N v₀.hom).IsMonoidal
  obtain ⟨s, hs, _⟩ := existsUnique_of_fullyFaithful a (Functor.isoWhiskerLeft P v₀)
  obtain ⟨t, ht, _⟩ := existsUnique_of_fullyFaithful b (Functor.isoWhiskerLeft N v₀)
  obtain ⟨r, ⟨hp, hn⟩, hr⟩ := existsUnique_tensorIdentityAut_of_sections k nd s t
  let v := F.leftUnitor.symm ≪≫ Functor.isoWhiskerRight r.val.asIso F ≪≫ F.leftUnitor ≪≫ v₀
  have spec (Z : Center C) : v.hom.app Z = F.map (r.app Z) ≫ v₀.hom.app Z := by
    change 𝟙 _ ≫ F.map (r.app Z) ≫ 𝟙 _ ≫ _ = _
    rw [Category.id_comp, Category.id_comp]
  refine ⟨v, ⟨?_, fun X => ?_, fun X => ?_⟩, ?_⟩
  · exact inferInstanceAs (F.leftUnitor.inv ≫ Functor.whiskerRight r.val.asIso.hom F ≫
      F.leftUnitor.hom ≫ v₀.hom).IsMonoidal
  · rw [spec, hp]
    exact (hs X).symm
  · rw [spec, hn]
    exact (ht X).symm
  rintro w ⟨hw, wp, wn⟩
  obtain ⟨q, hq, _⟩ := existsUnique_of_fullyFaithful w v₀
  have eq : q = r := by
    apply hr
    constructor
    · intro X
      apply F.map_injective
      apply (cancel_mono (v₀.hom.app ((P).obj X))).mp
      rw [← hq, wp]
      exact hs X
    · intro X
      apply F.map_injective
      apply (cancel_mono (v₀.hom.app ((N).obj X))).mp
      rw [← hq, wn]
      exact ht X
  subst q
  exact Iso.ext (NatTrans.ext (funext fun X => (hq X).trans (spec X).symm))

include k nd in
/-- Two monoidal comparisons with fully faithful source agree if they agree
on the positive and negative sections. -/
theorem iso_ext_of_sections (v w : F ≅ G) [v.hom.IsMonoidal] [w.hom.IsMonoidal]
    (hp : ∀ X, v.hom.app ((P).obj X) = w.hom.app ((P).obj X))
    (hn : ∀ X, v.hom.app ((N).obj X) = w.hom.app ((N).obj X)) :
    v = w := by
  let : (Functor.isoWhiskerLeft P w).hom.IsMonoidal :=
    inferInstanceAs (Functor.whiskerLeft P w.hom).IsMonoidal
  let : (Functor.isoWhiskerLeft N w).hom.IsMonoidal :=
    inferInstanceAs (Functor.whiskerLeft N w.hom).IsMonoidal
  exact (existsUnique_iso_of_sections k nd w (Functor.isoWhiskerLeft P w)
    (Functor.isoWhiskerLeft N w)).unique (y₁ := v) (y₂ := w)
      ⟨inferInstance, hp, hn⟩ ⟨inferInstance, fun _ => rfl, fun _ => rfl⟩

end CatLib.FusionCenter

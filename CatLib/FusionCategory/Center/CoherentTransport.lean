/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:24:51 +08:00
-/
module

public import CatLib.FusionCategory.Center.SectionExtension
public import CatLib.FusionCategory.BraidedAutSection

/-! # Coherence of transport on a nondegenerate center

Comparisons for the unit and products of transports need not be compatible
with each other. The positive and negative sections prescribe new comparisons
uniquely. Coherence follows by checking the diagrams on those two sections.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory

attribute [local instance] Abelian.hasFiniteBiproducts

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096

variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type*} [Category* C] [BraidedFusionCategory k C]
  {B : Type*} [Category* B] [MonoidalCategory B]
  (T : B ⥤ Center C ⥤ Center C) [∀ X, (T.obj X).Monoidal]

/-- Coherent composition of transports, written in evaluation order. -/
structure CoherentTransport where
  mul : ∀ X Y, T.obj X ⋙ T.obj Y ≅ T.obj (X ⊗ Y)
  unit : T.obj (𝟙_ B) ≅ 𝟭 (Center C)
  mul_monoidal : ∀ X Y, (mul X Y).hom.IsMonoidal
  unit_monoidal : unit.hom.IsMonoidal
  natural : ∀ {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') Z,
    (T.obj Y).map ((T.map f).app Z) ≫
      (T.map g).app ((T.obj X').obj Z) ≫ (mul X' Y').hom.app Z =
        (mul X Y).hom.app Z ≫ (T.map (f ⊗ₘ g)).app Z
  assoc : ∀ X Y L Z,
    (T.obj L).map ((mul X Y).hom.app Z) ≫
      (mul (X ⊗ Y) L).hom.app Z ≫ (T.map (α_ X Y L).hom).app Z =
        (mul Y L).hom.app ((T.obj X).obj Z) ≫ (mul X (Y ⊗ L)).hom.app Z
  left : ∀ X Z, (mul (𝟙_ B) X).hom.app Z ≫ (T.map (λ_ X).hom).app Z =
    (T.obj X).map (unit.hom.app Z)
  right : ∀ X Z, (mul X (𝟙_ B)).hom.app Z ≫ (T.map (ρ_ X).hom).app Z =
    unit.hom.app ((T.obj X).obj Z)

attribute [instance] CoherentTransport.mul_monoidal CoherentTransport.unit_monoidal

variable {T} in
/-- Compatibility of the unit and product comparisons with a given section. -/
structure CoherentTransport.Matches (S : CoherentTransport T) {J : C ⥤ Center C} [J.Monoidal]
    {A : B ⥤ BraidedAut k C} [A.Monoidal] (s : BraidedAut.SectionIso T J A) : Prop where
  mul : ∀ X Y U, (S.mul X Y).hom.app (J.obj U) = (s.mul X Y).hom.app U
  unit : ∀ U, S.unit.hom.app (J.obj U) = s.unit.hom.app U

variable (nd : IsMugerNondegenerate C)
  [∀ X, (T.obj X).IsEquivalence] [∀ {X Y} (f : X ⟶ Y), (T.map f).IsMonoidal]
  [IsGroupoid B]
  {E D : B ⥤ BraidedAut k C} [E.Monoidal] [D.Monoidal]
  (p : BraidedAut.SectionIso T (Center.ofBraided C) E)
  (n : BraidedAut.SectionIso T (reverseBraided (A := C)) D)

include nd in
private theorem extend_eq
    {F G : Center C ⥤ Center C} [F.Monoidal] [G.Monoidal] [F.IsEquivalence]
    (v w : F ≅ G)
    (hp : ∀ X, v.hom.app ((Center.ofBraided C).obj X) = w.hom.app ((Center.ofBraided C).obj X))
    (hn : ∀ X, v.hom.app ((reverseBraided (A := C)).obj X) =
        w.hom.app ((reverseBraided (A := C)).obj X))
    (hv : v.hom.IsMonoidal := by
      simp only [Iso.trans_hom, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
        Functor.mapIso_hom]
      infer_instance)
    (hw : w.hom.IsMonoidal := by
      simp only [Iso.trans_hom, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
        Functor.mapIso_hom]
      infer_instance) : v = w :=
  iso_ext_of_sections k nd v w hp hn

include nd p n in
/-- Coherence on both sections upgrades the existence of individual comparisons
to a coherent family on the whole center, with the prescribed restrictions. -/
theorem exists_coherentTransport
    (v₀ : ∀ X Y, T.obj X ⋙ T.obj Y ≅ T.obj (X ⊗ Y)) [∀ X Y, (v₀ X Y).hom.IsMonoidal]
    (a₀ : T.obj (𝟙_ B) ≅ 𝟭 (Center C)) [a₀.hom.IsMonoidal] :
    ∃ S : CoherentTransport T, S.Matches p ∧ S.Matches n := by
  choose v hv using fun X Y =>
    (existsUnique_iso_of_sections k nd (v₀ X Y) (p.mul X Y) (n.mul X Y)).exists
  have hm X Y := (hv X Y).1
  have hp X Y := (hv X Y).2.1
  have hn X Y := (hv X Y).2.2
  have : (p.unit ≪≫ (Center.ofBraided C).rightUnitor.symm).hom.IsMonoidal :=
    inferInstanceAs (p.unit.hom ≫ (Center.ofBraided C).rightUnitor.inv).IsMonoidal
  have : (n.unit ≪≫ (reverseBraided (A := C)).rightUnitor.symm).hom.IsMonoidal :=
    inferInstanceAs (n.unit.hom ≫ (reverseBraided (A := C)).rightUnitor.inv).IsMonoidal
  obtain ⟨a, ha, ap, an⟩ := (existsUnique_iso_of_sections k nd a₀
    (p.unit ≪≫ (Center.ofBraided C).rightUnitor.symm)
    (n.unit ≪≫ (reverseBraided (A := C)).rightUnitor.symm)).exists
  have ap' X : a.hom.app ((Center.ofBraided C).obj X) = p.unit.hom.app X :=
    (ap X).trans (Category.comp_id _)
  have an' X : a.hom.app ((reverseBraided (A := C)).obj X) = n.unit.hom.app X :=
    (an X).trans (Category.comp_id _)
  refine ⟨⟨v, a, hm, ha, ?_, ?_, ?_, ?_⟩, ⟨hp, ap'⟩, ⟨hn, an'⟩⟩
  · intro X X' Y Y' f g Z
    have h := extend_eq nd
      (Functor.isoWhiskerLeft (T.obj X) (T.mapIso (asIso g)) ≪≫
        Functor.isoWhiskerRight (T.mapIso (asIso f)) (T.obj Y') ≪≫ v X' Y')
      (v X Y ≪≫ T.mapIso (asIso (f ⊗ₘ g)))
      (p.mul_natural v hp (asIso f) (asIso g))
      (n.mul_natural v hn (asIso f) (asIso g))
    rw [← Category.assoc, (T.map g).naturality, Category.assoc]
    exact NatTrans.congr_app (congrArg Iso.hom h) Z
  · intro X Y L Z
    have h := extend_eq nd
      (Functor.isoWhiskerRight (v X Y) (T.obj L) ≪≫ v (X ⊗ Y) L ≪≫ T.mapIso (α_ X Y L))
      ((Functor.associator _ _ _) ≪≫ Functor.isoWhiskerLeft (T.obj X) (v Y L) ≪≫ v X (Y ⊗ L))
      (fun U => (p.mul_assoc v hp X Y L U).trans (Category.id_comp _).symm)
      (fun U => (n.mul_assoc v hn X Y L U).trans (Category.id_comp _).symm)
    exact (NatTrans.congr_app (congrArg Iso.hom h) Z).trans (Category.id_comp _)
  · intro X Z
    have h := extend_eq nd
      (v (𝟙_ B) X ≪≫ T.mapIso (λ_ X))
      (Functor.isoWhiskerRight a (T.obj X) ≪≫ (T.obj X).leftUnitor)
      (fun U => (p.mul_leftUnit v hp a ap' X U).trans (Category.comp_id _).symm)
      (fun U => (n.mul_leftUnit v hn a an' X U).trans (Category.comp_id _).symm)
    exact (NatTrans.congr_app (congrArg Iso.hom h) Z).trans (Category.comp_id _)
  · intro X Z
    have h := extend_eq nd
      (v X (𝟙_ B) ≪≫ T.mapIso (ρ_ X))
      (Functor.isoWhiskerLeft (T.obj X) a ≪≫ (T.obj X).rightUnitor)
      (fun U => (p.mul_rightUnit v hp a ap' X U).trans (Category.comp_id _).symm)
      (fun U => (n.mul_rightUnit v hn a an' X U).trans (Category.comp_id _).symm)
    exact (NatTrans.congr_app (congrArg Iso.hom h) Z).trans (Category.comp_id _)

include nd p n in
/-- Coherence on both sections upgrades the existence of individual comparisons
to a coherent family on the whole center. -/
theorem nonempty_coherentTransport
    (v₀ : ∀ X Y, T.obj X ⋙ T.obj Y ≅ T.obj (X ⊗ Y)) [∀ X Y, (v₀ X Y).hom.IsMonoidal]
    (a₀ : T.obj (𝟙_ B) ≅ 𝟭 (Center C)) [a₀.hom.IsMonoidal] :
    Nonempty (CoherentTransport T) :=
  ⟨(exists_coherentTransport T nd p n v₀ a₀).choose⟩

end CatLib.FusionCenter

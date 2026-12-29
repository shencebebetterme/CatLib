/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:03:03 +08:00
-/
module

public import CatLib.Classification.Modular.Pointed.Etale
public import CatLib.FusionCategory.CondensableTwist
public import CatLib.TensorCategory.SimpleGroup.Properties
public import CatLib.FusionCategory.Pointed.Braided.PrescribedDegrees
public import CatLib.FusionCategory.Pointed.Braided.Transport

/-! # Connected étale algebras in a labeled pointed category

The isotropic generator of a low-rank algebra class transforms by the
same isometry as its simple line. For an arbitrary ribbon structure the
twist on the algebra is trivial exactly when the dimension character
is trivial on that generator.
-/

@[expose] public section
noncomputable section
namespace CatLib.LowRankPointed.Label
open CategoryTheory MonoidalCategory PointedBraiding CondensableAlgebraClass
open scoped CategoryTheory.Obj
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    (a : Label) (E : LinearBraidedEquivalence ℂ a.Model C)

abbrev imageLine (g : a.1.G) := E.equiv.functor.obj (a.line g)

theorem imageGroup : TensorCategory.IsGroupOfSimples (a.imageLine E) :=
  a.groupOfSimples.map_of_isEquivalence E.equiv.functor

theorem imageSelf (g : a.1.G) :
    (β_ (a.imageLine E g) (a.imageLine E g)).hom = (a.form.q g : ℂ) • 𝟙 _ :=
  TensorCategory.map_braiding_self_eq_smul E.equiv.functor (a.self g)

def imageIndex (g : a.1.G) : SimpleClass C :=
  let := (a.imageGroup E).simple g
  SimpleClass.of (a.imageLine E g)

theorem imageIndex_surjective : Function.Surjective (a.imageIndex E) := by
  intro i
  obtain ⟨g, ⟨j⟩⟩ := (a.imageGroup E).exists_iso i.rep inferInstance
  let := (a.imageGroup E).simple g
  exact ⟨g, SimpleClass.eq_of_iso (SimpleClass.repOfIso (a.imageLine E g) ≪≫ j.symm)⟩

def character (r : RibbonStructure C) : a.1.G →* ℂˣ :=
  dimensionSign ℂ (a.imageGroup E) r

theorem character_sq (r : RibbonStructure C) (g : a.1.G) :
    a.character E r g ^ 2 = 1 :=
  dimensionSign_sq ℂ (a.imageGroup E) r g

/-- Recover the generator's subgroup using only the multiplicity vector. -/
theorem etaleEquiv_iff_multiplicity (x : a.isotropic) (y : CondensableAlgebraClass ℂ C) :
    a.etaleEquiv E x = y ↔ ∀ g,
      y.multiplicity (a.imageIndex E g) ≠ 0 ↔ g ∈ Subgroup.zpowers x.val := by
  refine Quotient.inductionOn y ?_
  intro A
  have ha : IsConnectedEtaleAlgebraObject ℂ A.obj.X := A.property
  rw [show Quotient.mk _ A = of ha from rfl, a.etaleEquiv_eq_iff E x ha]
  refine forall_congr' fun g => ?_
  let := (a.imageGroup E).simple g
  rw [multiplicity_of, imageIndex,
    (Linear.homCongr ℂ (SimpleClass.repOfIso (a.imageLine E g)) (Iso.refl A.obj.X)).finrank_eq,
    ← Nat.pos_iff_ne_zero, Module.finrank_pos_iff_exists_ne_zero]

theorem index_map (F : LinearBraidedEquivalence ℂ C C) (e : a.1.G ≃* a.1.G)
    (f : ∀ g, Nonempty (F.equiv.functor.obj (a.imageLine E g) ≅ a.imageLine E (e g)))
    (g : a.1.G) :
    SimpleClass.equivOfEquivalence F.equiv (a.imageIndex E g) = a.imageIndex E (e g) := by
  let := (a.imageGroup E).simple g
  let := (a.imageGroup E).simple (e g)
  exact SimpleClass.eq_of_iso (SimpleClass.mapRepIso F.equiv.functor (a.imageIndex E g) ≪≫
    F.equiv.functor.mapIso (SimpleClass.repOfIso (a.imageLine E g)) ≪≫
    (f g).some ≪≫ (SimpleClass.repOfIso (a.imageLine E (e g))).symm)

/-- The prescribed map on simple objects gives the corresponding map
of algebra classes, including their multiplication. -/
theorem map_etaleEquiv (F : LinearBraidedEquivalence ℂ C C) (e : a.1.G ≃* a.1.G)
    (f : ∀ g, Nonempty (F.equiv.functor.obj (a.imageLine E g) ≅ a.imageLine E (e g)))
    {x y : a.isotropic} (h : e x.val = y.val) :
    F.condensableClasses (a.etaleEquiv E x) = a.etaleEquiv E y := by
  symm
  apply (a.etaleEquiv_iff_multiplicity E y _).mpr
  intro g
  obtain ⟨g, rfl⟩ := e.surjective g
  rw [← a.index_map E F e f, multiplicity_map,
    (a.etaleEquiv_iff_multiplicity E x _).mp rfl g, ← h]
  simp only [Subgroup.mem_zpowers_iff, ← map_zpow, e.injective.eq_iff]

/-- A twist on an étale algebra is trivial if and only if its sign
character is trivial on the generator of its support. -/
theorem etale_trivial_iff (r : RibbonStructure C) (x : a.isotropic) :
    (a.etaleEquiv E x).TrivialTwist r ↔ a.character E r x.val = 1 := by
  have tw (g : a.1.G) (h : g ∈ Subgroup.zpowers x.val) :
      r.θ.hom.app (a.imageLine E g) = (a.character E r g : ℂ) • 𝟙 _ := by
    have q : a.form.q g = 1 := (a.isotropicEquiv x).property g h
    rw [twist_of_self ℂ (a.imageGroup E) r (a.imageSelf E), q]
    simp [character]
  generalize e : a.etaleEquiv E x = X
  revert e
  refine Quotient.inductionOn X ?_
  intro A hA
  have ha : IsConnectedEtaleAlgebraObject ℂ A.obj.X := A.property
  have test := (a.etaleEquiv_eq_iff E x ha).mp hA
  change r.θ.hom.app A.obj.X = 𝟙 A.obj.X ↔ _
  constructor
  · intro h
    obtain ⟨j, hj⟩ := (test x.val).mpr (Subgroup.mem_zpowers _)
    have nat : j ≫ r.θ.hom.app A.obj.X = r.θ.hom.app (a.imageLine E x.val) ≫ j :=
      r.θ.hom.naturality j
    erw [h, tw _ (Subgroup.mem_zpowers _), Category.comp_id, Linear.smul_comp,
      Category.id_comp] at nat
    apply Units.ext
    exact smul_left_injective ℂ hj (nat.symm.trans (one_smul ℂ j).symm)
  · intro h
    have fix (g : a.1.G) (j : a.imageLine E g ⟶ A.obj.X) :
        j ≫ r.θ.hom.app A.obj.X = j := by
      by_cases hj : j = 0
      · simp [hj]
      have hg := (test g).mp ⟨j, hj⟩
      have one : a.character E r g = 1 := by
        obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
        rw [map_zpow, h, one_zpow]
      have nat : j ≫ r.θ.hom.app A.obj.X = r.θ.hom.app (a.imageLine E g) ≫ j :=
        r.θ.hom.naturality j
      erw [nat, tw g hg, one, Units.val_one, one_smul, Category.id_comp]
    apply Semisimple.map_ext_simple (𝟭 C) (IsMultifusionCategory.semisimple ℂ A.obj.X)
    intro i f
    obtain ⟨g, ⟨j⟩⟩ := (a.imageGroup E).exists_iso i.rep inferInstance
    apply (cancel_epi j.inv).mp
    change j.inv ≫ f ≫ r.θ.hom.app A.obj.X = j.inv ≫ f ≫ 𝟙 A.obj.X
    erw [Category.comp_id, ← Category.assoc]
    exact fix g (j.inv ≫ f)

end CatLib.LowRankPointed.Label

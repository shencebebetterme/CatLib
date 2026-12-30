/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 17:34:00 +08:00
-/
module

public import CatLib.FusionCategory.Grading.RelativeHexagons
public import CatLib.TensorCategory.Crossed.Gauging

/-!
# Equivariance of the relative center crossing

The exchange with an ordinary central object is equivariant on all
central generators, and hence on their retracts. The conjugation
comparison then gives equivariance of the crossed braiding.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {k G C : Type*} [Field k] [IsAlgClosed k] [Group G] [Category* C]
    [FusionCategory k C] [Fintype (SimpleClass C)] {γ : FusionGrading k C G}
    {hf : γ.IsFaithful} [Fact γ.NeutralNonzero] [CategoricalGroupAction G (RelativeCenter (γ.component k C 1).ι)]
local notation "P" => γ.component k C 1
local notation "R" => RelativeCenter (ObjectProperty.ι (γ.component k C 1))
local notation "J" => RelativeCenter.restrict (ObjectProperty.ι (γ.component k C 1))
open CategoricalGroupAction Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
namespace RelativeTranslation
variable (s : RelativeTranslation γ hf)
local notation "T" g:max => act R g
local notation "E" => EquivariantObject G R
local notation "U" => RelativeCenter.forget (ObjectProperty.ι (γ.component k C 1))
local notation "b" => RelativeCenter.exchange (ObjectProperty.ι (γ.component k C 1))
variable {g h : G} {X Y Z X' Y' : RelativeCenter (γ.component k C 1).ι}
    {V W : Center C}

omit [Fact γ.NeutralNonzero] [CategoricalGroupAction G (RelativeCenter (γ.component k C 1).ι)] in
theorem exchange_restrict (W V : Center C) : (b ((J).obj W) V).hom = (J).map (β_ V W).inv := by
  have e : (b ((J).obj W) V).symm = (J).mapIso (β_ V W) := Iso.ext rfl
  exact congrArg Iso.inv e

theorem exchange_generator (h : G) (W V : Center C) :
    letI := s.tensorAction
    μ (T h) ((J).obj W) ((J).obj V) ≫ (T h).map (b ((J).obj W) V).hom ≫
      δ (T h) ((J).obj V) ((J).obj W) ≫ (s.u h V).hom ▷ (T h).obj ((J).obj W) =
    (T h).obj ((J).obj W) ◁ (s.u h V).hom ≫ (b ((T h).obj ((J).obj W)) V).hom := by
  let := s.tensorAction
  apply (cancel_mono ((J).obj V ◁ (s.u h W).hom)).mp
  simp only [Category.assoc]
  rw [← MonoidalCategory.tensorHom_def, ← RelativeCenter.exchange_natural,
    ← MonoidalCategory.tensorHom_def'_assoc, exchange_restrict]
  have a := s.μ_u h V W
  change μ (T h) ((J).obj V) ((J).obj W) ≫ (s.u h (V ⊗ W)).hom = _ at a
  rw [← a, δ_μ_assoc]
  erw [s.map_u h (β_ V W).inv, s.μ_u_assoc]

theorem exchange_translate (h : G) (X : R) (V : Center C) :
    letI := s.tensorAction
    μ (T h) X ((J).obj V) ≫ (T h).map (b X V).hom ≫
      δ (T h) ((J).obj V) X ≫ (s.u h V).hom ▷ (T h).obj X =
    (T h).obj X ◁ (s.u h V).hom ≫ (b ((T h).obj X) V).hom := by
  let := s.tensorAction
  obtain ⟨W,⟨r⟩⟩ := γ.relativeRetracts X
  apply (cancel_epi (((r.map (T h)).map (tensorRight ((T h).obj ((J).obj V)))).r)).mp
  let F := T h
  let f := r.r
  change F.map f ▷ F.obj ((J).obj V) ≫ _ = F.map f ▷ F.obj ((J).obj V) ≫ _
  have μf := μ_natural F f (𝟙 ((J).obj V))
  have δf := δ_natural F (𝟙 ((J).obj V)) f
  simp only [F.map_id, tensorHom_id, id_tensorHom] at μf δf
  rw [← Category.assoc, μf, Category.assoc, ← F.map_comp_assoc,
    RelativeCenter.exchange_natural, F.map_comp, Category.assoc,
    ← Category.assoc (F.map ((J).obj V ◁ f)), ← δf, Category.assoc, whisker_exchange,
    ← Category.assoc (δ F _ _), ← Category.assoc (F.map _),
    ← Category.assoc, s.exchange_generator h W V, Category.assoc,
    ← RelativeCenter.exchange_natural, ← whisker_exchange_assoc]

omit [Fact γ.NeutralNonzero] in
theorem probe_conjugate (g h : G) (p : Y ⟶ (J).obj V) :
    (conjugationIso R h g).hom.app Y ≫ s.probe (h*g*h⁻¹) (s.probe h p) =
      s.probe h (s.probe g p) := by
  have e := conjugationIso_u (s.comparison.obj V) h g
  change (conjugationIso R h g).hom.app ((J).obj V) ≫
    (T (h*g*h⁻¹)).map (s.u h V).hom ≫ (s.u (h*g*h⁻¹) V).hom =
    (T h).map (s.u g V).hom ≫ (s.u h V).hom at e
  simp only [probe, Functor.map_comp, Category.assoc]
  change _ ≫ (T h ⋙ T (h*g*h⁻¹)).map p ≫ _ = _
  rw [← NatTrans.naturality_assoc, e]
  rfl

theorem equivariance (h : G) (hx : γ.component k C g X.1) (Y : R) :
    letI := s.tensorAction
    μ (T h) X Y ≫ (T h).map (s.cross hx Y).hom ≫
      δ (T h) ((T g).obj Y) X ≫ (conjugationIso R h g).hom.app Y ▷ (T h).obj X =
      (s.cross (X := (T h).obj X) (s.translate h hx) ((T h).obj Y)).hom := by
  let := s.tensorAction
  obtain ⟨V,⟨r⟩⟩ := γ.relativeRetracts Y
  let p := s.probe h r.i
  let q := s.probe g r.i
  let i := (s.probeRetract (h*g*h⁻¹) (s.probeRetract h r)).map (tensorRight ((T h).obj X))
  apply (cancel_mono i.i).mp
  change (_ ≫ _) ≫ s.probe (h*g*h⁻¹) p ▷ _ = _ ≫ s.probe (h*g*h⁻¹) p ▷ _
  have a := s.cross_map (X := (T h).obj X) (s.translate h hx) p
  have d : δ (T h) ((T g).obj Y) X ≫ ((T h).map q ▷ (T h).obj X) =
      (T h).map (q ▷ X) ≫ δ (T h) ((J).obj V) X := by
    simpa only [CategoryTheory.Functor.map_id, tensorHom_id] using δ_natural (T h) q (𝟙 X)
  have m : μ (T h) X Y ≫ (T h).map (X ◁ r.i) =
      (T h).obj X ◁ (T h).map r.i ≫ μ (T h) X ((J).obj V) := by
    simpa only [CategoryTheory.Functor.map_id, id_tensorHom] using (μ_natural (T h) (𝟙 X) r.i).symm
  have z : (s.cross hx Y).hom ≫ q ▷ X = X ◁ r.i ≫ (b X V).hom := s.cross_map hx r.i
  change _ ≫ s.probe (h*g*h⁻¹) p ▷ (T h).obj X = _ at a
  simp only [Category.assoc, a]
  rw [← comp_whiskerRight, s.probe_conjugate g h r.i]
  change _ ≫ _ ≫ _ ≫ ((T h).map q ≫ (s.u h V).hom) ▷ _ = _
  rw [comp_whiskerRight, reassoc_of% d, ← Functor.map_comp_assoc, z, Functor.map_comp,
    Category.assoc, reassoc_of% m, s.exchange_translate, ← whiskerLeft_comp_assoc]
  rfl

end RelativeTranslation
end CatLib.FusionGrading

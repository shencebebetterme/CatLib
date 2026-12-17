/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:47:23 +08:00
-/
module

public import CatLib.FusionCategory.Grading.ImageConstituents
public import CatLib.FusionCategory.Deligne.Factors
public import CatLib.FusionCategory.Dimension.Deligne

/-! # Projecting simple labels of a Deligne product

Although projection onto a factor is not generally a tensor functor,
projection of simple labels respects duality and sends each constituent
of a product to a constituent in that factor.
-/

@[expose] public section
noncomputable section
namespace CatLib.DeligneTensorProduct
open CategoryTheory MonoidalCategory Limits Functor.Monoidal
open scoped Classical TensorProduct
attribute [local instance] Abelian.hasFiniteBiproducts fusionProductCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

universe u
variable (k : Type u) [Field k] [IsAlgClosed k] (C D : Type (u+1))
    [Category.{u} C] [Category.{u} D] [FusionCategory k C] [FusionCategory k D]

local notation "Q" => FusionProduct k C D
local notation "T" => purePairs k C D

/-- The pair description of simples needs no braidings on either factor. -/
theorem exists_simple_pair_of_fusion (i : SimpleClass Q) :
    ∃ (v : SimpleClass C) (w : SimpleClass D), Nonempty (i.rep ≅ (T).obj (v.rep,w.rep)) := by
  let c := labelEquiv k C
  let d := labelEquiv k D
  let sc := split_of_isAlgClosed C k
  let sd := split_of_isAlgClosed D k
  have hc := IsMultifusionCategory.semisimple (C := C) (k := k)
  have hd := IsMultifusionCategory.semisimple (C := D) (k := k)
  let e := simpleEquiv c d sc sd hc hd (ofFusion k C D)
  obtain ⟨p,rfl⟩ := e.surjective i
  exact ⟨c p.1,d p.2,⟨simpleEquivRepIso c d sc sd hc hd (ofFusion k C D) p ≪≫
    (ofFusionExteriorIso k C D).app _⟩⟩

omit [IsAlgClosed k] in
/-- Nonzero Hom between pure pairs implies nonzero Hom in the first factor. -/
theorem hom_left_of_pair {X Y : C} {V W : D}
    (f : (T).obj (X,V) ⟶ (T).obj (Y,W)) (hf : f ≠ 0) : ∃ a : X ⟶ Y, a ≠ 0 := by
  by_contra! zero
  let E := Mat_.embedding (LinearTensorProduct k C D)
  let A := LinearTensorProduct.exterior k C D
  have van (g : A.obj (X,V) ⟶ A.obj (Y,W)) : g = 0 := by
    change (X ⟶ Y) ⊗[k] (V ⟶ W) at g
    induction g using TensorProduct.inductionOn with
    | tmul x y => rw [zero x,TensorProduct.zero_tmul]
    | add x y hx hy => rw [hx,hy,zero_add]
  apply hf
  change E.obj (A.obj (X,V)) ⟶ E.obj (A.obj (Y,W)) at f
  rw [← E.map_preimage f,van (E.preimage f),E.map_zero]

/-- A product containing the unit identifies the second simple as the
dual of the first. -/
theorem second_eq_dual {i j : SimpleClass C} (g : 𝟙_ C ⟶ i.rep ⊗ j.rep) (ng : g ≠ 0) :
    j = fusionDualClass k i := by
  let := simple_rightDual k i.rep
  let e := tensorLeftHomLinearEquiv k (𝟙_ C) i.rep (i.repᘁ : C) j.rep
  let f := (ρ_ (i.repᘁ : C)).inv ≫ e.symm g
  have nz : f ≠ 0 := by
    intro h
    apply ng
    apply e.symm.injective
    rw [map_zero]
    apply (cancel_epi (ρ_ (i.repᘁ : C)).inv).mp
    simpa [f] using h
  let := isIso_of_hom_simple nz
  simpa only [SimpleClass.of_rep, fusionDualClass] using
    SimpleClass.of_eq_iff.mpr ⟨(asIso f).symm⟩

/-- The first-coordinate relation on simple classes of a Deligne product. -/
def leftLabels : TensorRelation k C Q where
  occurs i x := ∃ Y : D, Nonempty (x.rep ≅ (T).obj (i.rep,Y))
  unit := ⟨𝟙_ D,⟨fusionUnitClassRepIso k ≪≫ εIso (T) ≪≫
    (T).mapIso ((fusionUnitClassRepIso k).symm.prod (Iso.refl _))⟩⟩
  dual := by
    rintro i x ⟨Y,⟨e⟩⟩
    let := simple_rightDual k x.rep
    let dx : (fusionDualClass k x).rep ≅ x.repᘁ := SimpleClass.repOfIso _
    obtain ⟨j,v,⟨a⟩⟩ := exists_simple_pair_of_fusion k C D (fusionDualClass k x)
    let b := e ⊗ᵢ (dx.symm ≪≫ a)
    let c := εIso (T)
    let d := b ≪≫ μIso (T) (i.rep,Y) (j.rep,v.rep)
    let f := c.inv ≫ η_ x.rep (x.repᘁ : Q) ≫ d.hom
    have nz : f ≠ 0 := by
      intro h
      apply (exactPairing_maps_ne_zero x.rep (x.repᘁ : Q) (id_nonzero _)).1
      apply (cancel_mono d.hom).mp
      apply (cancel_epi c.inv).mp
      simpa [f] using h
    obtain ⟨g,ng⟩ := hom_left_of_pair k C D (X := 𝟙_ C) (V := 𝟙_ D)
      (Y := i.rep ⊗ j.rep) (W := Y ⊗ v.rep) f nz
    obtain rfl := second_eq_dual k C g ng
    exact ⟨v.rep,⟨a⟩⟩
  mul := by
    rintro i j x y z ⟨V,⟨a⟩⟩ ⟨W,⟨b⟩⟩ ⟨f,nz⟩
    obtain ⟨l,t,⟨e⟩⟩ := exists_simple_pair_of_fusion k C D z
    let d := (a ⊗ᵢ b) ≪≫ μIso (T) (i.rep,V) (j.rep,W)
    refine ⟨l,⟨t.rep,⟨e⟩⟩,hom_left_of_pair k C D (V := t.rep) (W := V ⊗ W)
      (e.inv ≫ f ≫ d.hom) ?_⟩
    intro h
    apply nz
    apply (cancel_mono d.hom).mp
    apply (cancel_epi e.inv).mp
    simpa using h

/-- All simples occur above a first coordinate. -/
theorem leftLabels_top : (leftLabels k C D).image ⊤ = ⊤ := by
  apply TensorRelation.image_top
  intro i
  obtain ⟨v,w,e⟩ := exists_simple_pair_of_fusion k C D i
  exact ⟨v,w.rep,e⟩

/-- The unit fiber of the projection is exactly the second factor. -/
theorem leftLabels_units : (leftLabels k C D).image IsSumOfTensorUnits =
    (TensorConstituents.ofFunctor k (rightFactor k C D)).image ⊤ := by
  let F := rightFactor k C D
  let ff := rightFullyFaithful k C D
  funext X
  apply propext
  constructor
  · intro h
    have : F.Full := ff.full
    have : F.Faithful := ff.faithful
    change (TensorConstituents.ofFunctor k F).image ⊤ X
    rw [TensorConstituents.image_top_eq, ← FusionImage.property k F ff]
    intro x f
    obtain ⟨i,hi,Y,⟨e⟩⟩ := h x f
    have eq : i = fusionUnitClass k :=
      (simpleSupport_unit_iff k _).mpr hi i ⟨𝟙 _, id_nonzero _⟩
    subst i
    exact ⟨Y,⟨(e ≪≫ (T).mapIso ((fusionUnitClassRepIso k).prod (Iso.refl Y))).symm⟩⟩
  · intro h x f
    obtain ⟨i,_,a,ha⟩ := h x f
    obtain ⟨Y,⟨e⟩⟩ := FusionImage.constituent k F ff (X := i.rep) («T» := x.rep) a ha
    refine ⟨fusionUnitClass k,?_,Y,⟨e.symm ≪≫ (T).mapIso
      ((fusionUnitClassRepIso k).symm.prod (Iso.refl Y))⟩⟩
    rw [← tensorSerreClosure_unit k]
    have t := tensorSerreClosure_isTensor (fun V : C => V = 𝟙_ C)
    exact t.of_iso (fusionUnitClassRepIso k).symm t.unit

end CatLib.DeligneTensorProduct

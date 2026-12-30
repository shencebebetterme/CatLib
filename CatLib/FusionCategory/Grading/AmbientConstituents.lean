/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:40:56 +08:00
-/
module

public import CatLib.FusionCategory.Grading.TensorRelation
public import CatLib.CategoryTheory.Semisimple.DominantConstituents
public import CatLib.CategoryTheory.Monoidal.Duality.MapPairing
public import CatLib.FusionCategory.Dimension.RegularHom
public import CatLib.CategoryTheory.Monoidal.Duality.RigidLinear

/-! # Constituents in the image of a tensor functor

The target fusion category may be a diagonal block in a larger
multifusion category. Its inclusion preserves tensor products but need
not preserve the unit. The unit need only be a summand.
-/

@[expose] public section
noncomputable section
namespace CatLib.TensorConstituents
open CategoryTheory MonoidalCategory Limits Functor.Monoidal Functor.LaxMonoidal
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

section Ambient
variable (k : Type*) [Field k] {C D T : Type*} [Category* C] [Category* D]
    [Category* T] [FusionCategory k C] [FusionCategory k D] [MultifusionCategory k T]
    (F : C ⥤ T) [F.Additive] [F.Monoidal]

omit [F.Monoidal] in
/-- A nonzero map into a tensor image has nonzero projection to the
image of at least one simple constituent. -/
theorem exists_simple_source {X : C} {Y : T} {f : Y ⟶ F.obj X} (hf : f ≠ 0) :
    ∃ l : SimpleClass C, (∃ g : Y ⟶ F.obj l.rep, g ≠ 0) ∧ ∃ p : l.rep ⟶ X, p ≠ 0 :=
  (IsMultifusionCategory.semisimple (k := k) X).exists_simple_source F hf

variable [IsAlgClosed k] (L : D ⥤ T) [L.Additive] [L.Full] [L.Faithful]
    (simple : ∀ X : D, Simple X → Simple (L.obj X))
    (unit : Retract (L.obj (𝟙_ D)) (𝟙_ T))
    (tensor : ∀ X Y : D, L.obj (X ⊗ Y) ≅ L.obj X ⊗ L.obj Y)

omit [IsAlgClosed k] [L.Faithful] in
include tensor simple in
/-- The only constituent in the chosen target lying below the ambient
unit is the unit of that target. -/
theorem label_of_unit {x : SimpleClass D} {f : L.obj x.rep ⟶ 𝟙_ T} (hf : f ≠ 0) :
    x = fusionUnitClass k := by
  let : Simple (L.obj x.rep) := simple x.rep inferInstance
  obtain ⟨r,hr⟩ := (IsMultifusionCategory.semisimple (k := k) _).simple_map_retract hf
  let : IsSplitMono f := IsSplitMono.mk' ⟨r,hr⟩
  let i := L.mapIso (λ_ x.rep).symm ≪≫ tensor _ _
  let p := i.hom ≫ L.obj (𝟙_ D) ◁ f ≫ (ρ_ _).hom
  let : Mono (L.obj (𝟙_ D) ◁ f) := inferInstanceAs (Mono ((tensorLeft _).map f))
  let : Mono p := mono_comp _ _
  have hp : L.preimage p ≠ 0 := by
    intro z
    have h : p = 0 := by rw [← L.map_preimage p, z, L.map_zero]
    exact Simple.not_isZero _ (IsZero.of_mono_eq_zero p h)
  let := FusionCategory.simpleUnit (C := D) k
  let := isIso_of_hom_simple hp
  exact (SimpleClass.eq_fusionUnitClass_iff k).mpr ⟨asIso (L.preimage p)⟩

omit [IsAlgClosed k] [F.Additive] [L.Full] in
include tensor simple unit in
/-- The right dual of a constituent remains a constituent. Transpose
the evaluation into the ambient unit using the image pairing. -/
theorem dual_occurs {i : SimpleClass C} {x : SimpleClass D}
    {f : L.obj x.rep ⟶ F.obj i.rep} (hf : f ≠ 0) :
    ∃ g : L.obj (fusionDualClass k x).rep ⟶ F.obj (fusionDualClass k i).rep, g ≠ 0 := by
  let : Simple (L.obj x.rep) := simple x.rep inferInstance
  obtain ⟨r,hr⟩ := (IsMultifusionCategory.semisimple (k := k) _).simple_map_retract hf
  let : IsSplitEpi r := IsSplitEpi.mk' ⟨f,hr⟩
  let X := x.repᘁ
  let : Epi (L.obj X ◁ r) := inferInstanceAs (Epi ((tensorLeft _).map r))
  let p := L.obj X ◁ r ≫ (tensor X x.rep).inv ≫ L.map (ε_ x.rep X) ≫ unit.i
  have nz : p ≠ 0 := by
    intro h
    apply (exactPairing_maps_ne_zero x.rep X (id_nonzero _)).2
    apply L.map_eq_zero_iff.mp
    apply (cancel_mono unit.i).mp
    apply (cancel_epi (tensor X x.rep).inv).mp
    apply (cancel_epi (L.obj X ◁ r)).mp
    simpa only [comp_zero, zero_comp] using h
  let := mapExactPairing F i.rep (i.repᘁ : C)
  let s := tensorRightHomLinearEquiv k (L.obj X) (F.obj i.rep) (F.obj (i.repᘁ)) (𝟙_ T)
  let := simple_rightDual k x.rep
  let := simple_rightDual k i.rep
  let a := L.mapIso (SimpleClass.repOfIso X)
  let b := (λ_ _).hom ≫ (F.mapIso (SimpleClass.repOfIso (i.repᘁ : C))).inv
  let : IsIso b := by unfold b; infer_instance
  refine ⟨a.hom ≫ s p ≫ b, ?_⟩
  intro z
  apply nz
  apply s.injective
  rw [map_zero]
  apply (cancel_mono b).mp
  apply (cancel_epi a.hom).mp
  simpa using z

/-- The ambient criterion for constituents. -/
def ambient : TensorConstituents k C D where
  occurs i x := ∃ f : L.obj x.rep ⟶ F.obj i.rep, f ≠ 0
  unit := by
    let a := L.mapIso (fusionUnitClassRepIso k)
    let b := εIso F ≪≫ (F.mapIso (fusionUnitClassRepIso k)).symm
    let : Simple (L.obj (fusionUnitClass k).rep) := simple _ inferInstance
    refine ⟨a.hom ≫ unit.i ≫ b.hom, fun z => ?_⟩
    exact Simple.not_isZero _ (IsZero.of_mono_eq_zero _ z)
  from_unit := by
    rintro x ⟨f,hf⟩
    let b := F.mapIso (fusionUnitClassRepIso k) ≪≫ (εIso F).symm
    exact label_of_unit k L simple tensor (f := f ≫ b.hom)
      (fun z => hf ((cancel_mono b.hom).mp (by simpa using z)))
  dual := by
    rintro i x ⟨f,hf⟩
    exact dual_occurs k F L simple unit tensor hf
  mul := by
    rintro i j x y z ⟨f,hf⟩ ⟨g,hg⟩ ⟨a,ha⟩
    let : Simple (L.obj x.rep) := simple _ inferInstance
    let : Simple (L.obj y.rep) := simple _ inferInstance
    obtain ⟨r,hr⟩ := (IsMultifusionCategory.semisimple (k := k) _).simple_map_retract hf
    obtain ⟨s,hs⟩ := (IsMultifusionCategory.semisimple (k := k) _).simple_map_retract hg
    let : Mono (f ⊗ₘ g) := mono_of_mono_fac (show (f ⊗ₘ g) ≫ (r ⊗ₘ s) = 𝟙 _ from
      by rw [tensorHom_comp_tensorHom,hr,hs,tensorHom_id,id_whiskerRight])
    apply exists_simple_source k F
      (f := L.map a ≫ (tensor _ _).hom ≫ (f ⊗ₘ g) ≫ μ F i.rep j.rep)
    intro eq
    exact ha (L.map_eq_zero_iff.mp ((cancel_mono ((tensor _ _).hom ≫
      (f ⊗ₘ g) ≫ μ F i.rep j.rep)).mp (by simpa using eq)))

end Ambient

variable (k : Type*) [Field k] [IsAlgClosed k] {C D : Type*} [Category* C] [Category* D]
    [FusionCategory k C] [FusionCategory k D] (F : C ⥤ D) [F.Additive] [F.Monoidal]

/-- Constituents of a tensor functor between fusion categories. -/
def ofFunctor : TensorConstituents k C D :=
  ambient k F (𝟭 D) (fun _ h => h) (Retract.refl _) (fun _ _ => Iso.refl _)

/-- A tensor functor has a nonzero row at every source simple. -/
theorem exists_target (i : SimpleClass C) :
    ∃ x, (ofFunctor k F).occurs i x := by
  let := SimpleClass.fintype k D
  by_contra! z
  apply (fusionFPDim_rep_pos k i).ne'
  rw [← fusionFPDim_map k F (fun X Y => (Functor.Monoidal.μIso F X Y).symm)
    (Functor.Monoidal.εIso F).symm, fusionFPDim_sum_simples]
  exact Finset.sum_eq_zero fun x _ => by
    have m : Module.finrank k (x.rep ⟶ F.obj i.rep) = 0 :=
      Nat.eq_zero_of_not_pos fun t => z x (show ∃ f : x.rep ⟶ F.obj i.rep, f ≠ 0 from
        Module.finrank_pos_iff_exists_ne_zero.mp t)
    rw [m,Nat.cast_zero,zero_mul]

theorem surjective_of_dominant (dom : IsDominant F)
    (j : SimpleClass D) : ∃ i, (ofFunctor k F).occurs i j :=
  IsDominant.exists_simple_map_of_semisimple (IsMultifusionCategory.semisimple (k := k))
    (IsMultifusionCategory.semisimple (k := k)) F dom j.rep

end CatLib.TensorConstituents

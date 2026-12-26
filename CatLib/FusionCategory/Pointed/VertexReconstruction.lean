/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 01:08:40 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.Classification
public import CatLib.FusionCategory.FusionMultiplicity.VertexTransport
public import CatLib.TwoCategory.Pointed.Rep.Lines
public import CatLib.Models.GradedVec.Twist.LabeledClassification

/-! # Reconstructing a pointed category with a prescribed associator -/

@[expose] public section
noncomputable section
namespace CatLib.PointedFusionCategory
open CategoryTheory MonoidalCategory Recoupling TwoCategory.Pointed TwistedGradedVec
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
universe u
section
variable {k G : Type u} [Field k] [Group G] {C : Type*} [Category.{u} C]
  [Abelian C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] {ω η : G → G → G → kˣ}
  (X : G → C) (v : ∀ a b : G, {d : G} → a*b = d → (X d ≅ X a ⊗ X b))
  (assoc : ∀ a b c,
    (v (a*b) c rfl).hom ≫ (v a b rfl).hom ▷ X c ≫ (α_ (X a) (X b) (X c)).hom =
    (ω a b c : k) • ((v a (b*c) (mul_assoc a b c).symm).hom ≫ X a ◁ (v b c rfl).hom))
  (hη : IsAssociatorCocycle η)
local notation "L" => basis hη
local notation "T" => TwistedGradedVec η hη

section
variable (F : C ⥤ TwistedGradedVec η hη) [F.Monoidal] [F.Linear k]
    (i : ∀ a, F.obj (X a) ≅ basis hη a)

omit [F.Linear k] [Abelian C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] in
include i in
private theorem vertex_factor (a b : G) :
    ∃ j : kˣ, mapVertex F (i a) (i b) (i (a*b)) (v a b rfl).hom =
      (j : k) • vertex hη a b rfl := by
  let t := (i (a*b)).symm ≪≫ F.mapIso (v a b rfl) ≪≫
    (Functor.Monoidal.μIso F (X a) (X b)).symm ≪≫ (i a ⊗ᵢ i b)
  let w := asIso (vertex hη a b rfl)
  obtain ⟨j,e⟩ := exists_unit_smul_id (GradedVec.line_scalars k (a*b)) (t ≪≫ w.symm)
  refine ⟨j,?_⟩
  change t.hom = (j : k) • w.hom
  change t.hom ≫ w.inv = (j : k) • 𝟙 _ at e
  apply (cancel_mono w.inv).mp
  rw [Linear.smul_comp,Iso.hom_inv_id,e]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
include i assoc in
theorem cohomologous_of_vertices : AssociatorCohomologous η ω := by
  choose j hj using vertex_factor X v hη F i
  have factor (a b : G) {d : G} (p : a*b = d) :
      mapVertex F (i a) (i b) (i d) (v a b p).hom = (j a b : k) • vertex hη a b p := by
    subst d
    exact hj a b
  refine ⟨j,fun a b c => ?_⟩
  have h := congrArg (mapTree F (i a) (i b) (i c) (i (a*b*c))) (assoc a b c)
  have linear (x : k) (f : X (a*b*c) ⟶ X a ⊗ X b ⊗ X c) :
      mapTree F (i a) (i b) (i c) (i (a*b*c)) (x • f) =
        x • mapTree F (i a) (i b) (i c) (i (a*b*c)) f := by
    simp only [mapTree,Functor.map_smul,Linear.smul_comp,Linear.comp_smul]
  have left := mapTree_left F (i a) (i b) (i c) (i (a*b*c)) (i (a*b))
    (v (a*b) c rfl).hom (v a b rfl).hom
  have right := mapTree_right F (i a) (i b) (i c) (i (a*b*c)) (i (b*c))
    (v a (b*c) (mul_assoc a b c).symm).hom (v b c rfl).hom
  rw [left,linear,right] at h
  simp only [factor,MonoidalLinear.whiskerLeft_smul,MonoidalLinear.smul_whiskerRight,
    Linear.smul_comp,Linear.comp_smul,smul_smul,vertex_assoc] at h
  have nz : vertex hη a (b*c) (mul_assoc a b c).symm ≫ L a ◁ vertex hη b c rfl ≠ 0 :=
    fun z => Simple.not_isZero (L (a*b*c)) (Limits.IsZero.of_mono_eq_zero _ z)
  rw [associatorCoboundary, ← mul_div_assoc, eq_div_iff_mul_eq']
  apply Units.ext
  apply smul_left_injective k nz
  simpa only [Units.val_mul,mul_assoc,mul_left_comm,mul_comm] using h

end

include assoc in
/-- Identifying the associator scalar in a chosen family of product bases
determines the twist up to a change of tensorator. -/
theorem reconstructWithVerticesOfSplit (split : IsSplit k C) (ss : ∀ Y : C, IsFiniteSemisimple Y)
    (hω : IsAssociatorCocycle ω)
    (label : G ≃ SimpleClass C) (rep : ∀ g, (label g).rep ≅ X g) (unit : X 1 ≅ 𝟙_ C) :
    ∃ E : TwistedGradedVec ω hω ≌ C, E.functor.Linear k ∧ Nonempty E.functor.Monoidal ∧
      ∀ a, Nonempty (E.functor.obj (GradedVec.line k a) ≅ X a) := by
  obtain ⟨ρ,hρ,E,lin,⟨mon⟩,lines⟩ := reconstructWithLabels k split ss
    label ⟨rep 1 ≪≫ unit⟩
    (fun a b => ⟨rep (a*b) ≪≫ v a b rfl ≪≫ (rep a ⊗ᵢ rep b).symm⟩)
  let := E.inverseMonoidal
  let : E.inverse.Additive := Functor.additive_of_preserves_binary_products _
  let t (a : G) := (lines a).some ≪≫ rep a
  let i (a : G) := E.inverse.mapIso (t a).symm ≪≫ (E.unitIso.app _).symm
  have h := cohomologous_of_vertices X v assoc hρ E.inverse i
  obtain ⟨U,l,⟨m⟩,u⟩ := (equivalent_preserving_lines_iff hω hρ).mpr
    ((hρ.cohomologyClass_eq_iff hω).mpr h).symm
  exact ⟨U.trans E,inferInstanceAs ((U.functor ⋙ E.functor).Linear k),⟨inferInstance⟩,
    fun a => ⟨E.functor.mapIso (u a).some ≪≫ t a⟩⟩

end

variable {k G : Type u} [Field k] [Group G] {C : Type*} [Category.{u} C]
  [FusionCategory k C] {ω : G → G → G → kˣ}
  (X : G → C) (v : ∀ a b : G, {d : G} → a*b = d → (X d ≅ X a ⊗ X b))
  (assoc : ∀ a b c,
    (v (a*b) c rfl).hom ≫ (v a b rfl).hom ▷ X c ≫ (α_ (X a) (X b) (X c)).hom =
    (ω a b c : k) • ((v a (b*c) (mul_assoc a b c).symm).hom ≫ X a ◁ (v b c rfl).hom))

include assoc in
/-- Identifying the associator scalar in a chosen family of product bases
determines the twist up to a change of tensorator. -/
theorem reconstructWithVertices [IsAlgClosed k] (hω : IsAssociatorCocycle ω)
    (label : G ≃ SimpleClass C) (rep : ∀ g, (label g).rep ≅ X g) (unit : X 1 ≅ 𝟙_ C) :
    ∃ E : TwistedGradedVec ω hω ≌ C, E.functor.Linear k ∧ Nonempty E.functor.Monoidal ∧
      ∀ a, Nonempty (E.functor.obj (GradedVec.line k a) ≅ X a) :=
  reconstructWithVerticesOfSplit X v assoc (split_of_isAlgClosed C k)
    (IsMultifusionCategory.semisimple (k := k)) hω label rep unit

end CatLib.PointedFusionCategory

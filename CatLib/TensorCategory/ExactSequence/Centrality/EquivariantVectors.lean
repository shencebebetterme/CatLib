/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 14:38:58 +08:00
-/
module

public import CatLib.TensorCategory.ExactSequence.Centrality.Equivariant

/-! # The universal vector of an equivariantization

The comparison square transports vectors, their tensor products and the
left adjunction. The free object on the unit becomes induction of the unit.
-/

@[expose] public section
noncomputable section
namespace CatLib.TensorFunctor.Equivariantization
open CategoryTheory Limits MonoidalCategory Category EquivariantObject
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts preservesBiproduct_of_preservesProduct

variable {G C D E : Type*} [Group G] [Category* C] [Category* D] [Category* E]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
    [CategoricalGroupAction G E] [MonoidalGroupAction G E]
    {F : C ⥤ D} [F.Monoidal] {J : C ⥤ EquivariantObject G E} [J.Monoidal]
    {K : D ⥤ E} [K.Monoidal] [K.IsEquivalence]
    (p : J ⋙ forget G E ≅ F ⋙ K) [p.hom.IsMonoidal]

omit [p.hom.IsMonoidal] in
def vectors (X : C) : (𝟙_ D ⟶ F.obj X) ≃ (𝟙_ E ⟶ (J.obj X).obj) :=
  (Functor.FullyFaithful.ofFullyFaithful K).homEquiv.trans
    ((εIso K).symm.homCongr (p.symm.app X))

omit [p.hom.IsMonoidal] [MonoidalCategory C] [MonoidalGroupAction G E] [F.Monoidal] [J.Monoidal] in
theorem vectors_apply (X : C) (v : 𝟙_ D ⟶ F.obj X) :
    vectors p X v = ε K ≫ K.map v ≫ p.inv.app X := rfl

omit [p.hom.IsMonoidal] [MonoidalCategory C] [MonoidalGroupAction G E] [F.Monoidal] [J.Monoidal] in
theorem natural {X Y : C} (f : X ⟶ Y) (v : 𝟙_ D ⟶ F.obj X) :
    vectors p Y (v ≫ F.map f) = vectors p X v ≫ (J.map f).hom := by
  simp only [vectors_apply,K.map_comp,assoc]
  erw [← p.inv.naturality f]
  rfl

theorem tensor {X Y : C} (v : 𝟙_ D ⟶ F.obj X) (w : 𝟙_ D ⟶ F.obj Y) :
    vectors p (X ⊗ Y) ((λ_ _).inv ≫ (v ⊗ₘ w) ≫ μ F X Y) =
      (λ_ (𝟙_ E)).inv ≫ (vectors p X v ⊗ₘ vectors p Y w) ≫ (μ J X Y).hom := by
  have eq : μ K _ _ ≫ K.map (μ F X Y) ≫ p.inv.app (X ⊗ Y) =
      (p.inv.app X ⊗ₘ p.inv.app Y) ≫ (μ J X Y).hom := by
    have m : p.inv.IsMonoidal := inferInstance
    have e := m.tensor X Y
    rw [comp_μ, comp_μ, assoc] at e
    erw [show μ (forget G E) (J.obj X) (J.obj Y) = 𝟙 _ from rfl, id_comp] at e
    exact e
  simp only [vectors_apply,K.map_comp,map_leftUnitor_inv,assoc]
  rw [← μ_natural_assoc,eq]
  rw [leftUnitor_inv_naturality_assoc, ← assoc (_ ◁ ε K), ← tensorHom_def']
  erw [tensorHom_comp_tensorHom_assoc,tensorHom_comp_tensorHom_assoc,assoc,assoc]

variable [Abelian E] [Finite G] [J.IsEquivalence] {L : D ⥤ C} (a : L ⊣ F)

omit [p.hom.IsMonoidal] [MonoidalCategory C] [MonoidalGroupAction G E] [F.Monoidal] [J.Monoidal] in
theorem induced_iso :
    IsIso (inductionDesc (Y := J.obj (L.obj (𝟙_ D))) (vectors p _ (a.unit.app (𝟙_ D)))) := by
  let X := L.obj (𝟙_ D)
  let v := vectors p X (a.unit.app (𝟙_ D))
  apply isIso_of_coyoneda_map_bijective
  intro Z
  let Y := J.objPreimage Z
  let i : J.obj Y ≅ Z := J.objObjPreimageIso Z
  let e := (Functor.FullyFaithful.ofFullyFaithful J).homEquiv (X := X) (Y := Y)
  let r := (e.symm.trans (a.homEquiv (𝟙_ D) Y)).trans ((vectors p Y).trans
    (inductionHomEquiv _ (J.obj Y)).symm)
  suffices (fun f : J.obj X ⟶ Z => inductionDesc (Y := J.obj X) v ≫ f) =
      ((i.symm.homToEquiv.trans r).trans i.homToEquiv) by rw [this]; exact Equiv.bijective _
  funext f
  obtain ⟨g,h⟩ := e.surjective (f ≫ i.inv)
  apply (cancel_mono i.inv).mp
  simp only [Equiv.trans_apply,Iso.homToEquiv_apply,assoc,Iso.hom_inv_id,comp_id]
  simp only [Iso.symm_hom,← h,r,Equiv.trans_apply,Equiv.symm_apply_apply]
  apply (inductionHomEquiv _ (J.obj Y)).injective
  rw [Equiv.apply_symm_apply]
  change inductionι G (𝟙_ E) ≫ (inductionDesc (Y := J.obj X) v).hom ≫ (J.map g).hom =
    vectors p Y (a.unit.app (𝟙_ D) ≫ F.map g)
  rw [inductionι_desc_assoc,natural]

local notation "P" => L.obj (𝟙_ D)
local notation "I" => 𝟙_ (EquivariantObject G E)

omit [p.hom.IsMonoidal] in
/-- The universal element translated by a group element. -/
def column (g : G) : 𝟙_ D ⟶ F.obj (P) :=
  (vectors p _).symm (translate g (I) (J.obj (P)) (vectors p _ (a.unit.app (𝟙_ D))))

omit [Finite G] [Abelian E] [J.IsEquivalence] [MonoidalCategory C]
  [F.Monoidal] [J.Monoidal] [p.hom.IsMonoidal] in
theorem column_map (g : G) :
    vectors p _ (column p a g) =
      translate g (I) (J.obj (P)) (vectors p _ (a.unit.app (𝟙_ D))) :=
  Equiv.apply_symm_apply _ _

omit [Finite G] [Abelian E] [J.IsEquivalence] in
theorem diagonal (g : G) (f : P ⟶ P ⊗ P)
    (h : a.unit.app (𝟙_ D) ≫ F.map f =
      (λ_ _).inv ≫ (a.unit.app (𝟙_ D) ⊗ₘ a.unit.app (𝟙_ D)) ≫ μ F (P) (P)) :
    column p a g ≫ F.map f = (λ_ _).inv ≫ (column p a g ⊗ₘ column p a g) ≫ μ F (P) (P) := by
  apply (vectors p _).injective
  rw [natural,tensor,column_map]
  let v := vectors p (P) (a.unit.app (𝟙_ D))
  have e : v ≫ (J.map f).hom =
      (λ_ (I)).inv.hom ≫ (v ⊗ₘ v) ≫ (μ J (P) (P)).hom := by
    unfold v
    rw [← natural,h]
    exact tensor p _ _
  have t := congrArg (translate g (I) (J.obj ((P) ⊗ (P)))) e
  erw [translate_comp g (I) (J.obj (P)), translate_hom, translate_comp g (I) ((I) ⊗ (I)),
    translate_hom, translate_comp g _ (J.obj (P) ⊗ J.obj (P)), translate_tensor,
    translate_hom] at t
  exact t

variable [Abelian D]

omit [p.hom.IsMonoidal] [MonoidalCategory C] [F.Monoidal] [J.Monoidal] in
theorem column_iso : IsIso (biproduct.desc (f := fun _ : G => 𝟙_ D) (column p a)) := by
  let := K.additive_of_preserves_binary_products
  let V := fun _ : G => 𝟙_ D
  let v := vectors p (P) (a.unit.app (𝟙_ D))
  let i : (⨁ orbit G (𝟙_ E)) ≅ K.obj (⨁ V) :=
    biproduct.mapIso (fun g => ((I).u g) ≪≫ εIso K) ≪≫ (K.mapBiproduct V).symm
  suffices IsIso (K.map (biproduct.desc (f := V) (column p a))) from
    isIso_of_reflects_iso _ K
  apply (isIso_comp_left_iff i.hom _).mp
  apply (isIso_comp_right_iff _ (p.inv.app (P))).mp
  have eq : (i.hom ≫ K.map (biproduct.desc (f := V) (column p a))) ≫ p.inv.app (P) =
      (inductionDesc (Y := J.obj (P)) v).hom := by
    apply biproduct.hom_ext'
    intro g
    dsimp only [i,Iso.trans_hom,Iso.symm_hom,biproduct.mapIso,inductionDesc]
    erw [assoc,assoc,biproduct.ι_map_assoc,Functor.mapBiproduct_inv,
      biproduct.ι_desc_assoc,← K.map_comp_assoc,biproduct.ι_desc,biproduct.ι_desc]
    change (((I).u g).hom ≫ ε K) ≫ _ = _
    rw [assoc]
    change ((I).u g).hom ≫ vectors p _ (column p a g) = _
    rw [column_map,translate,Iso.hom_inv_id_assoc]
  rw [eq]
  let := induced_iso p a
  exact inferInstanceAs (IsIso ((forget G E).map (inductionDesc (Y := J.obj (P)) v)))

end CatLib.TensorFunctor.Equivariantization

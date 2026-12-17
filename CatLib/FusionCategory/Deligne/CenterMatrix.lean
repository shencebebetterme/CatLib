/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 00:07:52 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.MatrixTensor
public import CatLib.CategoryTheory.Monoidal.RelativeCenterTransport
public import CatLib.FusionCategory.Center.Abelian

/-! # Central objects in the additive envelope

The singleton inclusion `C → Mat(C)` induces a fully faithful braided tensor
functor on Drinfeld centers. For a central object `(X,c)`, the half-braiding
at a finite family `(Yᵢ)` has the entries `c(Yᵢ)` on the permutation matrix
`(⋆,i) ↦ (i,⋆)`. No semisimplicity of `C` is needed.
-/

@[expose] public section
noncomputable section
namespace CatLib.AdditiveEnvelope
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.Monoidal
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {C : Type*} [Category* C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]
local notation "J" => Mat_.embedding C

/-- Move a central singleton past the whole family by moving it past each entry. -/
def singletonCrossing (Z : Center C) (M : Mat_ C) :
    (J).obj Z.1 ⊗ M ≅ M ⊗ (J).obj Z.1 :=
  reindexIso (Equiv.prodComm _ _) (fun t => Z.2.β (M.X t.2))

omit [MonoidalPreadditive C] in
private theorem crossing_hom (Z : Center C) (M : Mat_ C) :
    (singletonCrossing Z M).hom =
      reindexMap (M := tensorFamily ((J).obj Z.1) M) (N := tensorFamily M ((J).obj Z.1))
        (Equiv.prodComm _ _) (fun t => (Z.2.β (M.X t.2)).hom) := rfl

omit [MonoidalPreadditive C] in
private theorem assoc_hom (M N P : Mat_ C) : (α_ M N P).hom =
    reindexMap (M := tensorFamily (tensorFamily M N) P) (N := tensorFamily M (tensorFamily N P))
      (Equiv.prodAssoc M.ι N.ι P.ι) (fun i => (α_ (M.X i.1.1) (N.X i.1.2) (P.X i.2)).hom) := rfl

omit [MonoidalPreadditive C] in
private theorem assoc_inv (M N P : Mat_ C) : (α_ M N P).inv =
    reindexMap (M := tensorFamily M (tensorFamily N P)) (N := tensorFamily (tensorFamily M N) P)
      (Equiv.prodAssoc M.ι N.ι P.ι).symm (fun i => (α_ (M.X i.1) (N.X i.2.1) (P.X i.2.2)).inv) := by
  change reindexMap _ _ = _
  congr 1
  funext i
  exact Category.id_comp _

omit [MonoidalPreadditive C] in
private theorem whisker_left (M : Mat_ C) {P Q : Mat_ C} (g : P ⟶ Q) :
    M ◁ g = kronecker (𝟙 M) g := rfl

omit [MonoidalPreadditive C] in
private theorem whisker_right {M N : Mat_ C} (f : M ⟶ N) (P : Mat_ C) :
    f ▷ P = kronecker f (𝟙 P) := rfl

/-- The half-braiding of the singleton in the additive envelope. -/
def singletonHalf (Z : Center C) : HalfBraiding ((J).obj Z.1) where
  β := singletonCrossing Z
  naturality {M N} f := by
    funext ⟨⟨⟩,i⟩ ⟨j,⟨⟩⟩
    let X := (J).obj Z.1
    have a := comp_reindexMap_apply (kronecker (𝟙 X) f) (K := tensorFamily N X)
      (Equiv.prodComm _ _) (fun t => (Z.2.β (N.X t.2)).hom) (PUnit.unit,i) (PUnit.unit,j)
    have b := reindexMap_comp_apply (M := tensorFamily X M) (N := tensorFamily M X)
      (Equiv.prodComm _ _) (fun t => (Z.2.β (M.X t.2)).hom)
      (kronecker f (𝟙 X)) (PUnit.unit,i) (j,PUnit.unit)
    refine a.trans (Eq.trans ?_ b.symm)
    change ((𝟙 X) PUnit.unit PUnit.unit ⊗ₘ f i j) ≫ (Z.2.β _).hom =
      (Z.2.β _).hom ≫ (f i j ⊗ₘ (𝟙 X) PUnit.unit PUnit.unit)
    erw [Mat_.id_apply_self, id_tensorHom, tensorHom_id, Z.2.naturality]
  monoidal M N := by
    simp only [whisker_left, whisker_right, assoc_hom, assoc_inv, crossing_hom,
      id_eq_reindex, kronecker_reindex, reindexMap_comp]
    refine reindexMap_congr (fun i => rfl) (fun i => ?_)
    rcases i with ⟨⟨⟩,a,b⟩
    change (Z.2.β (M.X a ⊗ N.X b)).hom ≫ 𝟙 _ = _
    simp only [Category.comp_id, Z.2.monoidal, ← tensorHom_id, ← id_tensorHom]
    rfl

/-- Intertwiners are determined by the corresponding crossing squares in `C`. -/
theorem singleton_comm_iff {X Y : Center C} (f : X.1 ⟶ Y.1) :
    (∀ M, (J).map f ▷ M ≫ (singletonCrossing Y M).hom =
      (singletonCrossing X M).hom ≫ M ◁ (J).map f) ↔
    ∀ U, f ▷ U ≫ (Y.2.β U).hom = (X.2.β U).hom ≫ U ◁ f := by
  let V := (J).obj X.1
  let W := (J).obj Y.1
  have test (M : Mat_ C) (i j : M.ι) :
      (((J).map f ▷ M ≫ (singletonCrossing Y M).hom) (PUnit.unit,i) (j,PUnit.unit) =
        ((singletonCrossing X M).hom ≫ M ◁ (J).map f) (PUnit.unit,i) (j,PUnit.unit)) ↔
      (f ⊗ₘ (𝟙 M) i j) ≫ (Y.2.β (M.X j)).hom =
        (X.2.β (M.X i)).hom ≫ ((𝟙 M) i j ⊗ₘ f) := by
    have a := comp_reindexMap_apply (kronecker ((J).map f) (𝟙 M)) (K := tensorFamily M W)
      (Equiv.prodComm _ _) (fun t => (Y.2.β (M.X t.2)).hom) (PUnit.unit,i) (PUnit.unit,j)
    have b := reindexMap_comp_apply (M := tensorFamily V M) (N := tensorFamily M V)
      (Equiv.prodComm _ _) (fun t => (X.2.β (M.X t.2)).hom)
      (kronecker (𝟙 M) ((J).map f)) (PUnit.unit,i) (j,PUnit.unit)
    exact ⟨fun h => a.symm.trans (h.trans b), fun h => a.trans (h.trans b.symm)⟩
  constructor
  · intro h U
    have e := (test ((J).obj U) PUnit.unit PUnit.unit).mp (by rw [h])
    simpa only [Mat_.id_apply_self, tensorHom_id, id_tensorHom] using! e
  · intro h M
    funext ⟨⟨⟩,i⟩ ⟨j,⟨⟩⟩
    apply (test M i j).mpr
    by_cases e : i = j
    · subst j
      rw [Mat_.id_apply_self, tensorHom_id, id_tensorHom, h]
    · simp [Mat_.id_apply_of_ne _ _ _ e]

/-- The singleton inclusion on Drinfeld centers. -/
def centerEmbedding (C : Type*) [Category* C] [Preadditive C] [MonoidalCategory C]
    [MonoidalPreadditive C] : Center C ⥤ Center (Mat_ C) where
  obj X := ⟨_,singletonHalf X⟩
  map f := ⟨(Mat_.embedding C).map f.f, (singleton_comm_iff f.f).mpr f.comm⟩
  map_id X := Center.ext _ _ ((Mat_.embedding C).map_id X.1)
  map_comp f g := Center.ext _ _ ((Mat_.embedding C).map_comp f.f g.f)

instance : (centerEmbedding C).Faithful where
  map_injective e := Center.ext _ _ ((J).map_injective (congrArg Center.Hom.f e))

instance : (centerEmbedding C).Full where
  map_surjective {X Y} f := by
    obtain ⟨g,hg⟩ := (J).map_surjective (show (J).obj X.1 ⟶ (J).obj Y.1 from f.f)
    refine ⟨⟨g, (singleton_comm_iff g).mp ?_⟩, Center.ext _ _ hg⟩
    rw [hg]
    exact f.comm

instance : (centerEmbedding C).Additive where
  map_add := fun {_ _ _ _} => Center.ext _ _ (J).map_add

instance (k : Type*) [Field k] [Linear k C] [MonoidalLinear k C] :
    (centerEmbedding C).Linear k where
  map_smul f c := Center.ext _ _ ((J).map_smul c f.f)

omit [MonoidalPreadditive C] in
private theorem singletonTensor_hom (X Y : C) : (singletonTensorIso X Y).hom =
    reindexMap (M := tensorFamily ((J).obj X) ((J).obj Y)) (N := (J).obj (X ⊗ Y))
      (Equiv.punitProd PUnit) (fun _ => 𝟙 _) := by
  funext ⟨⟨⟩,⟨⟩⟩ ⟨⟩
  exact (reindexMap_apply (M := tensorFamily ((J).obj X) ((J).obj Y)) (N := (J).obj (X ⊗ Y))
    (Equiv.punitProd PUnit) (fun _ => 𝟙 _) (PUnit.unit, PUnit.unit)).symm

omit [MonoidalPreadditive C] in
private theorem unit_crossing (M : Mat_ C) :
    (singletonCrossing (𝟙_ (Center C)) M).hom = (λ_ M).hom ≫ (ρ_ M).inv := by
  have a : (λ_ M).hom = reindexMap (M := tensorFamily unitFamily M) (N := M)
      (Equiv.punitProd M.ι) (fun i => (λ_ (M.X i.2)).hom) := rfl
  have b : (ρ_ M).inv = reindexMap (M := M) (N := tensorFamily M unitFamily)
      (Equiv.prodPUnit M.ι).symm (fun i => (ρ_ (M.X i)).inv) := by
    change reindexMap _ _ = _
    congr 1
    funext i
    exact Category.id_comp _
  rw [a,b,reindexMap_comp,crossing_hom]
  refine reindexMap_congr (fun i => rfl) (fun i => ?_)
  exact Category.comp_id _

/-- The tensor comparison between two singletons intertwines all half-braidings. -/
theorem tensor_crossing (X Y : Center C) (M : Mat_ C) :
    (singletonTensorIso X.1 Y.1).hom ▷ M ≫ (singletonCrossing (X ⊗ Y) M).hom =
    ((α_ ((J).obj X.1) ((J).obj Y.1) M).hom ≫
      (J).obj X.1 ◁ (singletonCrossing Y M).hom ≫ (α_ _ _ _).inv ≫
      (singletonCrossing X M).hom ▷ (J).obj Y.1 ≫ (α_ _ _ _).hom) ≫
      M ◁ (singletonTensorIso X.1 Y.1).hom := by
  simp only [whisker_left, whisker_right, assoc_hom, assoc_inv, crossing_hom,
    singletonTensor_hom, id_eq_reindex, kronecker_reindex, reindexMap_comp]
  refine reindexMap_congr (fun i => rfl) (fun i => ?_)
  rcases i with ⟨⟨⟨⟩,⟨⟩⟩,i⟩
  change ((𝟙 (X.1 ⊗ Y.1) ⊗ₘ 𝟙 (M.X i)) ≫ ((Center.tensorObj X Y).2.β (M.X i)).hom) ≫ 𝟙 _ =
    ((α_ X.1 Y.1 (M.X i)).hom ≫ (𝟙 X.1 ⊗ₘ (Y.2.β (M.X i)).hom) ≫
      (α_ X.1 (M.X i) Y.1).inv ≫ ((X.2.β (M.X i)).hom ⊗ₘ 𝟙 Y.1) ≫
      (α_ (M.X i) X.1 Y.1).hom) ≫ (𝟙 (M.X i) ⊗ₘ 𝟙 (X.1 ⊗ Y.1))
  simp only [Center.tensorObj_snd_β, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom,
    whiskerRightIso_hom, id_tensorHom_id, Category.id_comp, Category.comp_id,
    ← tensorHom_id, ← id_tensorHom]

/-- Comparison of the tensor units in the two centers. -/
def centerUnitIso : 𝟙_ (Center (Mat_ C)) ≅ (centerEmbedding C).obj (𝟙_ (Center C)) := by
  let f : 𝟙_ (Center (Mat_ C)) ⟶ (centerEmbedding C).obj (𝟙_ (Center C)) :=
    ⟨𝟙 _, fun M => by
      rw [id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id]
      exact unit_crossing M⟩
  letI : IsIso f.f := inferInstanceAs (IsIso (𝟙 (𝟙_ (Mat_ C))))
  exact Center.isoMk f

/-- Tensorator of the central singleton inclusion. -/
def centerTensorIso (X Y : Center C) : (centerEmbedding C).obj X ⊗ (centerEmbedding C).obj Y ≅
    (centerEmbedding C).obj (X ⊗ Y) := by
  let f : (centerEmbedding C).obj X ⊗ (centerEmbedding C).obj Y ⟶ (centerEmbedding C).obj (X ⊗ Y) :=
    ⟨(singletonTensorIso X.1 Y.1).hom, tensor_crossing X Y⟩
  letI : IsIso f.f := inferInstanceAs (IsIso (singletonTensorIso X.1 Y.1).hom)
  exact Center.isoMk f

instance : (centerEmbedding C).Monoidal := Functor.CoreMonoidal.toMonoidal {
  εIso := centerUnitIso
  μIso := centerTensorIso
  μIso_hom_natural_left := fun f Y => Center.ext _ _ (μ_natural_left (J) f.f Y.1)
  μIso_hom_natural_right := fun X f => Center.ext _ _ (μ_natural_right (J) X.1 f.f)
  associativity := fun X Y Z => Center.ext _ _ (Functor.LaxMonoidal.associativity (J) X.1 Y.1 Z.1)
  left_unitality := fun X => Center.ext _ _ (Functor.LaxMonoidal.left_unitality (J) X.1)
  right_unitality := fun X => Center.ext _ _ (Functor.LaxMonoidal.right_unitality (J) X.1) }

instance : (centerEmbedding C).Braided where
  braided X Y := by
    apply Center.ext
    change (singletonTensorIso X.1 Y.1).hom ≫ (J).map (X.2.β Y.1).hom =
      (singletonCrossing X ((J).obj Y.1)).hom ≫ (singletonTensorIso Y.1 X.1).hom
    funext ⟨⟨⟩,⟨⟩⟩ ⟨⟩
    have h := reindexMap_comp_apply
      (M := tensorFamily ((J).obj X.1) ((J).obj Y.1))
      (N := tensorFamily ((J).obj Y.1) ((J).obj X.1))
      (Equiv.prodComm _ _) (fun _ => (X.2.β Y.1).hom) (singletonTensorIso Y.1 X.1).hom
      (PUnit.unit,PUnit.unit) PUnit.unit
    refine Eq.trans ?_ h.symm
    change ((singletonTensorIso X.1 Y.1).hom ≫ (J).map (X.2.β Y.1).hom) _ _ =
      (X.2.β Y.1).hom ≫ 𝟙 _
    let : Unique ((J).obj (X.1 ⊗ Y.1)).ι := inferInstanceAs (Unique PUnit)
    rw [Mat_.comp_apply, Fintype.sum_unique]
    exact (Category.id_comp _).trans (Category.comp_id _).symm

end CatLib.AdditiveEnvelope

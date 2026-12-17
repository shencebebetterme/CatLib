/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 19:32:54 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.AdditiveEnvelope
public import Mathlib.CategoryTheory.Monoidal.Linear
public import CatLib.CategoryTheory.Monoidal.Duality.BiproductDuality

/-! # The tensor product in the additive envelope

The product of two finite families is indexed by pairs. Morphisms tensor by
the Kronecker product. Reindexing along the associativity and unit bijections
provides the coherence isomorphisms.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped Classical
namespace CatLib.AdditiveEnvelope
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {C : Type*} [Category* C] [Preadditive C]

/-- A matrix supported on the graph of a reindexing, with one specified entry in each row. -/
def reindexMap {M N : Mat_ C} (e : M.ι ≃ N.ι) (f : ∀ i, M.X i ⟶ N.X (e i)) : M ⟶ N :=
  fun i j => if h : e i = j then f i ≫ eqToHom (congrArg N.X h) else 0

@[simp] theorem reindexMap_apply {M N : Mat_ C} (e : M.ι ≃ N.ι) (f : ∀ i, M.X i ⟶ N.X (e i)) (i : M.ι) :
    reindexMap e f i (e i) = f i := by simp [reindexMap]

theorem reindexMap_ne {M N : Mat_ C} (e : M.ι ≃ N.ι) (f : ∀ i, M.X i ⟶ N.X (e i)) {i j} (h : e i ≠ j) :
    reindexMap e f i j = 0 := dite_eq_right h

@[simp] theorem reindexMap_comp_apply {M N K : Mat_ C} (e : M.ι ≃ N.ι) (f : ∀ i, M.X i ⟶ N.X (e i))
    (g : N ⟶ K) (i : M.ι) (j : K.ι) : (reindexMap e f ≫ g) i j = f i ≫ g (e i) j := by
  rw [Mat_.comp_apply, Finset.sum_eq_single (e i), reindexMap_apply]
  · intro l _ hl
    rw [reindexMap_ne _ _ hl.symm, zero_comp]
  · simp

@[simp] theorem comp_reindexMap_apply {M N K : Mat_ C} (f : M ⟶ N) (e : N.ι ≃ K.ι) (g : ∀ i, N.X i ⟶ K.X (e i))
    (i : M.ι) (j : N.ι) : (f ≫ reindexMap e g) i (e j) = f i j ≫ g j := by
  rw [Mat_.comp_apply, Finset.sum_eq_single j, reindexMap_apply]
  · intro l _ hl
    rw [reindexMap_ne _ _ (fun h => hl (e.injective h)), comp_zero]
  · simp

theorem reindexMap_comp {M N K : Mat_ C} (e : M.ι ≃ N.ι) (d : N.ι ≃ K.ι)
    (f : ∀ i, M.X i ⟶ N.X (e i)) (g : ∀ i, N.X i ⟶ K.X (d i)) :
    reindexMap e f ≫ reindexMap d g = reindexMap (e.trans d) (fun i => f i ≫ g (e i)) := by
  funext i j
  rw [reindexMap_comp_apply]
  by_cases h : d (e i) = j
  · subst j
    simp [reindexMap]
  · simp [reindexMap, h]

theorem id_eq_reindex (M : Mat_ C) : 𝟙 M = reindexMap (Equiv.refl M.ι) (fun _ => 𝟙 _) := by
  funext i j
  simp [Mat_.id_apply, reindexMap]

theorem reindexMap_congr {M N : Mat_ C} {e d : M.ι ≃ N.ι} {f : ∀ i, M.X i ⟶ N.X (e i)}
    {g : ∀ i, M.X i ⟶ N.X (d i)} (h : ∀ i, e i = d i)
    (w : ∀ i, f i ≫ eqToHom (congrArg N.X (h i)) = g i) : reindexMap e f = reindexMap d g := by
  obtain rfl : e = d := Equiv.ext h
  exact congrArg (reindexMap e) (funext (fun i => by simpa using w i))

/-- An isomorphism of families consisting of a reindexing and componentwise isomorphisms. -/
def reindexIso {M N : Mat_ C} (e : M.ι ≃ N.ι) (f : ∀ i, M.X i ≅ N.X (e i)) : M ≅ N where
  hom := reindexMap e (fun i => (f i).hom)
  inv := reindexMap e.symm (fun j => eqToHom (congrArg N.X (e.apply_symm_apply j)).symm ≫ (f (e.symm j)).inv)
  hom_inv_id := by
    funext i j
    rw [reindexMap_comp_apply]
    by_cases h : i = j
    · subst j
      simp [reindexMap]
    · rw [reindexMap_ne _ _ (by simpa using h), comp_zero, Mat_.id_apply_of_ne _ _ _ h]
  inv_hom_id := by
    funext i j
    rw [reindexMap_comp_apply]
    by_cases h : i = j
    · subst j
      simp [reindexMap, Category.assoc]
    · rw [reindexMap_ne _ _ (by simpa using h), comp_zero, Mat_.id_apply_of_ne _ _ _ h]

variable [MonoidalCategory C] [MonoidalPreadditive C]

/-- The family of all pairwise tensor products. -/
def tensorFamily (M N : Mat_ C) : Mat_ C := ⟨M.ι × N.ι, fun ij => M.X ij.1 ⊗ N.X ij.2⟩

/-- Kronecker product of two matrices of morphisms. -/
def kronecker {M N P Q : Mat_ C} (f : M ⟶ N) (g : P ⟶ Q) : tensorFamily M P ⟶ tensorFamily N Q :=
  fun i j => f i.1 j.1 ⊗ₘ g i.2 j.2

theorem kronecker_reindex {M N P Q : Mat_ C} (e : M.ι ≃ N.ι) (d : P.ι ≃ Q.ι)
    (f : ∀ i, M.X i ⟶ N.X (e i)) (g : ∀ i, P.X i ⟶ Q.X (d i)) :
    kronecker (reindexMap e f) (reindexMap d g) =
      reindexMap (M := tensorFamily M P) (N := tensorFamily N Q) (e.prodCongr d) (fun i => f i.1 ⊗ₘ g i.2) := by
  funext ⟨i,j⟩ ⟨a,b⟩
  change reindexMap e f i a ⊗ₘ reindexMap d g j b = _
  let u (z : (tensorFamily M P).ι) := f z.1 ⊗ₘ g z.2
  let ed : (tensorFamily M P).ι ≃ (tensorFamily N Q).ι := e.prodCongr d
  by_cases h : e i = a
  · subst a
    by_cases h' : d j = b
    · subst b
      rw [reindexMap_apply, reindexMap_apply]
      exact (reindexMap_apply (M := tensorFamily M P) (N := tensorFamily N Q) ed u (i,j)).symm
    · rw [reindexMap_ne _ _ h', MonoidalPreadditive.tensor_zero]
      exact (reindexMap_ne (M := tensorFamily M P) (N := tensorFamily N Q) ed u (i := (i,j)) (j := (e i,b))
        (fun eq => h' (congrArg Prod.snd eq))).symm
  · rw [reindexMap_ne _ _ h, MonoidalPreadditive.zero_tensor]
    exact (reindexMap_ne (M := tensorFamily M P) (N := tensorFamily N Q) ed u (i := (i,j)) (j := (a,b))
      (fun eq => h (congrArg Prod.fst eq))).symm

theorem kronecker_comp {M N P A B D : Mat_ C} (f : M ⟶ N) (g : A ⟶ B) (h : N ⟶ P) (l : B ⟶ D) :
    kronecker f g ≫ kronecker h l = kronecker (f ≫ h) (g ≫ l) := by
  funext ⟨i,j⟩ ⟨a,b⟩
  change (∑ z : N.ι × B.ι, (f i z.1 ⊗ₘ g j z.2) ≫ (h z.1 a ⊗ₘ l z.2 b)) =
    (∑ z : N.ι, f i z ≫ h z a) ⊗ₘ (∑ z : B.ι, g j z ≫ l z b)
  simp only [tensorHom_comp_tensorHom, Fintype.sum_prod_type, sum_tensor, tensor_sum]
  exact Finset.sum_comm

/-- The tensor unit is the singleton family on the original tensor unit. -/
abbrev unitFamily : Mat_ C := (Mat_.embedding C).obj (𝟙_ C)

instance : MonoidalCategoryStruct (Mat_ C) where
  tensorObj := tensorFamily
  tensorHom := kronecker
  whiskerLeft X _ _ f := kronecker (𝟙 X) f
  whiskerRight f Y := kronecker f (𝟙 Y)
  tensorUnit := unitFamily
  associator M N P := reindexIso (Equiv.prodAssoc M.ι N.ι P.ι)
    (fun i => α_ (M.X i.1.1) (N.X i.1.2) (P.X i.2))
  leftUnitor M := reindexIso (Equiv.punitProd M.ι) (fun i => λ_ (M.X i.2))
  rightUnitor M := reindexIso (Equiv.prodPUnit M.ι) (fun i => ρ_ (M.X i.1))

omit [MonoidalPreadditive C] in
theorem tensorHom_eq {M N P Q : Mat_ C} (f : M ⟶ N) (g : P ⟶ Q) : f ⊗ₘ g = kronecker f g := rfl
omit [MonoidalPreadditive C] in
theorem associator_hom (M N P : Mat_ C) : (α_ M N P).hom =
    reindexMap (M := tensorFamily (tensorFamily M N) P) (N := tensorFamily M (tensorFamily N P))
      (Equiv.prodAssoc M.ι N.ι P.ι) (fun i => (α_ (M.X i.1.1) (N.X i.1.2) (P.X i.2)).hom) := rfl
omit [MonoidalPreadditive C] in
theorem leftUnitor_hom (M : Mat_ C) : (λ_ M).hom =
    reindexMap (M := tensorFamily unitFamily M) (N := M) (Equiv.punitProd M.ι) (fun i => (λ_ (M.X i.2)).hom) := rfl
omit [MonoidalPreadditive C] in
theorem rightUnitor_hom (M : Mat_ C) : (ρ_ M).hom =
    reindexMap (M := tensorFamily M unitFamily) (N := M) (Equiv.prodPUnit M.ι) (fun i => (ρ_ (M.X i.1)).hom) := rfl

instance : MonoidalCategory (Mat_ C) := MonoidalCategory.ofTensorHom
  (id_tensorHom_id := fun M N => by
    simp only [tensorHom_eq, id_eq_reindex]
    erw [kronecker_reindex]
    refine reindexMap_congr (fun i => ?_) (fun i => ?_)
    · rfl
    change (𝟙 (M.X i.1) ⊗ₘ 𝟙 (N.X i.2)) ≫ 𝟙 _ = 𝟙 _
    simp)

  (id_tensorHom := by intros; rfl) (tensorHom_id := by intros; rfl)
  (tensorHom_comp_tensorHom := kronecker_comp)
  (associator_naturality := fun {M N P M' N' P'} f g h => by
    funext ⟨⟨i,j⟩,l⟩ ⟨x,y,z⟩
    have a := comp_reindexMap_apply (kronecker (kronecker f g) h)
      (K := tensorFamily M' (tensorFamily N' P')) (Equiv.prodAssoc M'.ι N'.ι P'.ι)
      (fun t => (α_ _ _ _).hom) ((i,j),l) ((x,y),z)
    have b := reindexMap_comp_apply (M := tensorFamily (tensorFamily M N) P) (N := tensorFamily M (tensorFamily N P))
      (Equiv.prodAssoc M.ι N.ι P.ι) (fun t => (α_ _ _ _).hom)
      (kronecker f (kronecker g h)) ((i,j),l) (x,y,z)
    exact a.trans ((associator_naturality (f i x) (g j y) (h l z)).trans b.symm))
  (leftUnitor_naturality := fun {M N} f => by
    funext ⟨⟨⟩,i⟩ j
    have a := comp_reindexMap_apply (kronecker (𝟙 (unitFamily (C := C))) f)
      (K := N) (Equiv.punitProd N.ι) (fun t => (λ_ _).hom) (PUnit.unit,i) (PUnit.unit,j)
    have b := reindexMap_comp_apply (M := tensorFamily unitFamily M)
      (Equiv.punitProd M.ι) (fun t => (λ_ _).hom) f (PUnit.unit,i) j
    refine a.trans (Eq.trans ?_ b.symm)
    change (((𝟙 (unitFamily (C := C))) PUnit.unit PUnit.unit ⊗ₘ f i j) ≫ (λ_ _).hom) = (λ_ _).hom ≫ f i j
    erw [Mat_.id_apply_self, id_tensorHom, leftUnitor_naturality])
  (rightUnitor_naturality := fun {M N} f => by
    funext ⟨i,⟨⟩⟩ j
    have a := comp_reindexMap_apply (kronecker f (𝟙 (unitFamily (C := C))))
      (K := N) (Equiv.prodPUnit N.ι) (fun t => (ρ_ _).hom) (i,PUnit.unit) (j,PUnit.unit)
    have b := reindexMap_comp_apply (M := tensorFamily M unitFamily)
      (Equiv.prodPUnit M.ι) (fun t => (ρ_ _).hom) f (i,PUnit.unit) j
    refine a.trans (Eq.trans ?_ b.symm)
    change ((f i j ⊗ₘ (𝟙 (unitFamily (C := C))) PUnit.unit PUnit.unit) ≫ (ρ_ _).hom) = (ρ_ _).hom ≫ f i j
    erw [Mat_.id_apply_self, tensorHom_id, rightUnitor_naturality])
  (pentagon := fun W X Y Z => by
    simp only [tensorHom_eq, associator_hom, id_eq_reindex, kronecker_reindex, reindexMap_comp]
    refine reindexMap_congr (fun i => ?_) (fun i => ?_)
    · rfl
    rcases i with ⟨⟨⟨w,x⟩,y⟩,z⟩
    change (((α_ (W.X w) (X.X x) (Y.X y)).hom ⊗ₘ 𝟙 (Z.X z)) ≫ (α_ _ _ _).hom ≫
      (𝟙 (W.X w) ⊗ₘ (α_ (X.X x) (Y.X y) (Z.X z)).hom)) ≫ 𝟙 _ = _
    simp only [Category.comp_id, id_tensorHom, tensorHom_id, MonoidalCategory.pentagon]
    rfl)
  (triangle := fun X Y => by
    simp only [tensorHom_eq, associator_hom, leftUnitor_hom, rightUnitor_hom, id_eq_reindex,
      kronecker_reindex, reindexMap_comp]
    refine reindexMap_congr (fun i => ?_) (fun i => ?_)
    · rfl
    rcases i with ⟨⟨x,⟨⟩⟩,y⟩
    change ((α_ (X.X x) (𝟙_ C) (Y.X y)).hom ≫ (𝟙 (X.X x) ⊗ₘ (λ_ (Y.X y)).hom)) ≫ 𝟙 _ =
      (ρ_ (X.X x)).hom ⊗ₘ 𝟙 (Y.X y)
    simp)

instance : MonoidalPreadditive (Mat_ C) where
  whiskerLeft_zero := by intros; funext i j; exact MonoidalPreadditive.tensor_zero _
  zero_whiskerRight := by intros; funext i j; exact MonoidalPreadditive.zero_tensor _
  whiskerLeft_add f g := by funext i j; exact MonoidalPreadditive.tensor_add _ _ _
  add_whiskerRight f g := by funext i j; exact MonoidalPreadditive.add_tensor _ _ _

instance (R : Type*) [Semiring R] [Linear R C] [MonoidalLinear R C] : MonoidalLinear R (Mat_ C) where
  whiskerLeft_smul X _ _ r f := by
    funext i j
    change (𝟙 X) i.1 j.1 ⊗ₘ (r • f i.2 j.2) = r • ((𝟙 X) i.1 j.1 ⊗ₘ f i.2 j.2)
    simp [MonoidalCategory.tensorHom_def, Linear.comp_smul]
  smul_whiskerRight r _ _ f X := by
    funext i j
    change (r • f i.1 j.1) ⊗ₘ (𝟙 X) i.2 j.2 = r • (f i.1 j.1 ⊗ₘ (𝟙 X) i.2 j.2)
    simp [MonoidalCategory.tensorHom_def, Linear.smul_comp]

private instance singletonUnique (X : C) : Unique ((Mat_.embedding C).obj X).ι := inferInstanceAs (Unique PUnit)
private instance productUnique (M N : Mat_ C) [Unique M.ι] [Unique N.ι] : Unique (M ⊗ N).ι :=
  ⟨⟨(default, default)⟩, fun _ => Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩
private instance familyUnique (M N : Mat_ C) [Unique M.ι] [Unique N.ι] : Unique (tensorFamily M N).ι :=
  productUnique M N
private instance unitUnique : Unique (𝟙_ (Mat_ C)).ι := inferInstanceAs (Unique PUnit)

/-- On singleton families the tensor comparison has the identity as its only entry. -/
def singletonTensorIso (X Y : C) :
    (Mat_.embedding C).obj X ⊗ (Mat_.embedding C).obj Y ≅ (Mat_.embedding C).obj (X ⊗ Y) where
  hom := fun _ _ => 𝟙 _
  inv := fun _ _ => 𝟙 _
  hom_inv_id := by funext i j; have : i = j := Subsingleton.elim _ _; subst j; simp [Mat_.comp_apply]
  inv_hom_id := by funext i j; have : i = j := Subsingleton.elim _ _; subst j; simp [Mat_.comp_apply]

omit [MonoidalCategory C] [MonoidalPreadditive C] in
private theorem entry_comp_unique {M N K : Mat_ C} [Unique N.ι] (f : M ⟶ N) (g : N ⟶ K) (i : M.ι) (j : K.ι) :
    (f ≫ g) i j = f i default ≫ g default j := by rw [Mat_.comp_apply, Fintype.sum_unique]

omit [MonoidalCategory C] [MonoidalPreadditive C] in
private theorem entry_reindex_unique {M N : Mat_ C} [Subsingleton N.ι] (e : M.ι ≃ N.ι)
    (f : ∀ i, M.X i ⟶ N.X (e i)) (i : M.ι) (j : N.ι) :
    reindexMap e f i j = f i ≫ eqToHom (congrArg N.X (Subsingleton.elim (e i) j)) := by
  simp [reindexMap, Subsingleton.elim (e i) j]

omit [MonoidalCategory C] [MonoidalPreadditive C] in
private theorem id_entry_unique (M : Mat_ C) [Subsingleton M.ι] (i j : M.ι) :
    (𝟙 M) i j = eqToHom (congrArg M.X (Subsingleton.elim i j)) := by
  obtain rfl : i = j := Subsingleton.elim _ _
  simp

omit [MonoidalPreadditive C] in
private theorem whiskerL_entry (M : Mat_ C) {P Q : Mat_ C} (g : P ⟶ Q) (i j) :
    (M ◁ g) i j = (𝟙 M) i.1 j.1 ⊗ₘ g i.2 j.2 := rfl
omit [MonoidalPreadditive C] in
private theorem whiskerR_entry {M N : Mat_ C} (f : M ⟶ N) (P : Mat_ C) (i j) :
    (f ▷ P) i j = f i.1 j.1 ⊗ₘ (𝟙 P) i.2 j.2 := rfl

-- Every index in the structure maps on singleton families is unique.
local macro "singleton_entries" : tactic => `(tactic|
  (funext i j
   simp only [entry_comp_unique, Iso.refl_hom, associator_hom, leftUnitor_hom, rightUnitor_hom,
     whiskerL_entry, whiskerR_entry, entry_reindex_unique, id_entry_unique, singletonTensorIso,
     Mat_.embedding_map, eqToHom_refl, Category.comp_id, Category.id_comp,
     id_tensorHom_id, id_tensorHom, tensorHom_id, id_whiskerRight, whiskerLeft_id]
   all_goals try rfl))

instance : (Mat_.embedding C).Monoidal := Functor.CoreMonoidal.toMonoidal {
  εIso := Iso.refl _
  μIso := singletonTensorIso
  μIso_hom_natural_left := fun f Y => by singleton_entries
  μIso_hom_natural_right := fun X f => by singleton_entries
  associativity := fun X Y Z => by
    singleton_entries
    change 𝟙 _ ≫ (α_ X Y Z).hom = (α_ X Y Z).hom ≫ 𝟙 _
    simp
  left_unitality := fun X => by singleton_entries
  right_unitality := fun X => by singleton_entries }

/-- The singleton embeddings of a dual pair are again a dual pair. -/
@[instance_reducible] def singletonPairing (X Y : C) [ExactPairing X Y] :
    ExactPairing ((Mat_.embedding C).obj X) ((Mat_.embedding C).obj Y) where
  coevaluation' := fun _ _ => η_ X Y
  evaluation' := fun _ _ => ε_ X Y
  coevaluation_evaluation' := by
    funext i j
    change (_ ≫ (reindexIso _ _).inv ≫ _) i j = ((reindexIso _ _).hom ≫ (reindexIso _ _).inv) i j
    simp only [entry_comp_unique, reindexIso, entry_reindex_unique, whiskerL_entry, whiskerR_entry,
      id_entry_unique, eqToHom_refl, Category.comp_id, Category.id_comp]
    change (𝟙 Y ⊗ₘ η_ X Y) ≫ (α_ _ _ _).inv ≫ (ε_ X Y ⊗ₘ 𝟙 Y) = (ρ_ Y).hom ≫ (λ_ Y).inv
    simp
  evaluation_coevaluation' := by
    funext i j
    change (_ ≫ (reindexIso _ _).hom ≫ _) i j = ((reindexIso _ _).hom ≫ (reindexIso _ _).inv) i j
    simp only [entry_comp_unique, reindexIso, entry_reindex_unique, whiskerL_entry, whiskerR_entry,
      id_entry_unique, eqToHom_refl, Category.comp_id, Category.id_comp]
    change (η_ X Y ⊗ₘ 𝟙 X) ≫ (α_ _ _ _).hom ≫ (𝟙 X ⊗ₘ ε_ X Y) = (λ_ X).hom ≫ (ρ_ X).inv
    simp

instance [RigidCategory C] : RigidCategory (Mat_ C) where
  rightDual M := by
    let (i : M.ι) : HasRightDual ((Mat_.embedding C).obj (M.X i)) := {
      rightDual := (Mat_.embedding C).obj ((M.X i)ᘁ : C)
      exact := singletonPairing _ _ }
    exact hasRightDualOfBiproduct _ (Mat_.isoBiproductEmbedding M)
  leftDual M := by
    let (i : M.ι) : HasLeftDual ((Mat_.embedding C).obj (M.X i)) := {
      leftDual := (Mat_.embedding C).obj (ᘁ(M.X i) : C)
      exact := singletonPairing _ _ }
    exact hasLeftDualOfBiproduct _ (Mat_.isoBiproductEmbedding M)

end CatLib.AdditiveEnvelope

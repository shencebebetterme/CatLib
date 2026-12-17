/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 00:54:53 +08:00
-/
module

public import CatLib.CategoryTheory.Semisimple.FiniteFunctorAdjoint
public import CatLib.CategoryTheory.Abelian.FiniteRightAdjoint

/-! # Adjoints on orthogonal homogeneous components

Suppose that `F : C ⥤ D` permutes the homogeneous components of two
categories. For `Y ∈ D_{σ g}`, one only needs to represent
`Hom(F(-),Y)` on `C_g`. On every other component both sides of the
representing isomorphism are zero. The dual argument gives the left adjoint.

In a graded monoidal category with finite semisimple components, this
applies to multiplication by any homogeneous object. The ambient category
need not have direct sums across distinct components.
-/

@[expose] public section
noncomputable section
namespace CatLib.GradedAdjoints
open CategoryTheory Limits MonoidalCategory Opposite
set_option backward.isDefEq.respectTransparency false
universe v u

/-- A finite semisimple presentation of `C` by an equivalence `A ≌ C`.
Only the inherited linear structure on `C` is used. -/
structure FiniteModel (k : Type*) [Field k] (C : Type*) [Category* C] [Preadditive C]
    [Linear k C] where
  A : Type u
  [cat : Category.{v} A]
  [abelian : Abelian A]
  [linear : Linear k A]
  [finite : FiniteAbelianCategory k A]
  ss : ∀ X : A, IsFiniteSemisimple X
  equiv : A ≌ C
  [additive : equiv.functor.Additive]
  [map_linear : equiv.functor.Linear k]

attribute [instance] FiniteModel.cat FiniteModel.abelian FiniteModel.linear
  FiniteModel.finite FiniteModel.additive FiniteModel.map_linear

section Models
variable {k : Type*} [Field k] {C D : Type*} [Category* C] [Category* D]

/-- A finite semisimple abelian category presents itself. -/
def FiniteModel.self (k : Type*) [Field k] (C : Type*) [Category* C] [Abelian C]
    [Linear k C] [FiniteAbelianCategory k C] (ss : ∀ X : C, IsFiniteSemisimple X) :
    FiniteModel k C where
  A := C
  ss := ss
  equiv := CategoryTheory.Equivalence.refl
  additive := inferInstanceAs (𝟭 C).Additive
  map_linear := inferInstanceAs ((𝟭 C).Linear k)

variable [Preadditive C] [Preadditive D] [Linear k C] [Linear k D]

/-- Any linear functor between finite semisimple categories admits both adjoints.
Transporting along equivalences avoids imposing a second additive structure. -/
theorem FiniteModel.adjoints (c : FiniteModel k C) (d : FiniteModel k D)
    (F : C ⥤ D) [F.Additive] [F.Linear k] : F.IsLeftAdjoint ∧ F.IsRightAdjoint := by
  let E := c.equiv.functor ⋙ F ⋙ d.equiv.inverse
  let (X : c.A) := projective_of_semisimple c.ss X
  let := (exact_of_all_projective E).2
  rw [← Functor.isLeftAdjoint_comp_iff_left F d.equiv.inverse,
    ← Functor.isRightAdjoint_comp_iff_left F d.equiv.inverse,
    ← Functor.isLeftAdjoint_comp_iff_right c.equiv.functor,
    ← Functor.isRightAdjoint_comp_iff_right c.equiv.functor]
  exact ⟨FiniteRightAdjoint.isLeftAdjoint k E, Semisimple.isRightAdjoint k E c.ss⟩

end Models

section Components
variable {C D : Type*} [Category* C] [Category* D] {G L : Type*}

/-- The full subcategory `C_g` of objects of degree `g`. -/
abbrev fiber (d : C → G) (g : G) : ObjectProperty C := fun X => d X = g

variable (d : C → G) (e : D → L) (σ : G ≃ L) (F : C ⥤ D)
  (h : ∀ X, e (F.obj X) = σ (d X))

/-- Restrict a homogeneous functor to `F_g : C_g ⥤ D_{σ g}`. -/
def component (g : G) : (fiber d g).FullSubcategory ⥤ (fiber e (σ g)).FullSubcategory :=
  (fiber e (σ g)).lift ((fiber d g).ι ⋙ F) fun X => (h X.obj).trans (congrArg σ X.property)

instance [Preadditive C] [Preadditive D] [F.Additive] (g : G) :
    (component d e σ F h g).Additive :=
  ⟨fun {_ _ _ _} => ObjectProperty.hom_ext _ F.map_add⟩

instance {k : Type*} [Field k] [Preadditive C] [Preadditive D] [Linear k C] [Linear k D]
    [F.Additive] [F.Linear k] (g : G) : (component d e σ F h g).Linear k :=
  ⟨fun f c => ObjectProperty.hom_ext _ (F.map_smul c f.hom)⟩

variable [HasZeroMorphisms C] [HasZeroMorphisms D]
  (orth : ∀ {X Y : C} (f : X ⟶ Y), d X ≠ d Y → f = 0)
  (orth' : ∀ {X Y : D} (f : X ⟶ Y), e X ≠ e Y → f = 0)
  {g : G} (Y : (fiber e (σ g)).FullSubcategory) (T : (fiber d g).FullSubcategory)

include orth orth' in
/-- A representing object in `C_g` represents `Hom_D(F(-),Y)` on all of `C`.
The universal arrow is the image of the identity of the local representative. -/
def representableBy (r : ((component d e σ F h g).op ⋙ yoneda.obj Y).RepresentableBy T) :
    (F.op ⋙ yoneda.obj Y.obj).RepresentableBy T.obj := by
  let t : F.obj T.obj ⟶ Y.obj := (r.homEquiv (𝟙 T)).hom
  have bij (X : C) : Function.Bijective (fun f : X ⟶ T.obj => F.map f ≫ t) := by
    by_cases hx : d X = g
    · let x : (fiber d g).FullSubcategory := ⟨X,hx⟩
      let a := (fiber d g).fullyFaithfulι.homEquiv (X := x) (Y := T)
      let b := (fiber e (σ g)).fullyFaithfulι.homEquiv
        (X := (component d e σ F h g).obj x) (Y := Y)
      let m := (a.symm.trans r.homEquiv).trans b
      have eq : (fun f : X ⟶ T.obj => F.map f ≫ t) = m := by
        funext f
        have p := r.homEquiv_comp (a.symm f) (𝟙 T)
        rw [Category.comp_id] at p
        exact congrArg b p.symm
      rw [eq]
      exact m.bijective
    · have a (f : X ⟶ T.obj) : f = 0 := orth f (fun p => hx (p.trans T.property))
      have b (f : F.obj X ⟶ Y.obj) : f = 0 :=
        orth' f (fun p => hx (σ.injective ((h X).symm.trans (p.trans Y.property))))
      exact ⟨fun f l _ => (a f).trans (a l).symm, fun l => ⟨0,(b _).trans (b l).symm⟩⟩
  refine { homEquiv := fun {X} => Equiv.ofBijective _ (bij X), homEquiv_comp := ?_ }
  intro X X' f l
  change F.map (f ≫ l) ≫ t = F.map f ≫ F.map l ≫ t
  rw [F.map_comp, Category.assoc]

include orth orth' in
/-- A corepresenting object in `C_g` corepresents `Hom_D(Y,F(-))` globally. -/
def corepresentableBy (r : (component d e σ F h g ⋙ coyoneda.obj (op Y)).CorepresentableBy T) :
    (F ⋙ coyoneda.obj (op Y.obj)).CorepresentableBy T.obj := by
  let t : Y.obj ⟶ F.obj T.obj := (r.homEquiv (𝟙 T)).hom
  have bij (X : C) : Function.Bijective (fun f : T.obj ⟶ X => t ≫ F.map f) := by
    by_cases hx : d X = g
    · let x : (fiber d g).FullSubcategory := ⟨X,hx⟩
      let a := (fiber d g).fullyFaithfulι.homEquiv (X := T) (Y := x)
      let b := (fiber e (σ g)).fullyFaithfulι.homEquiv
        (X := Y) (Y := (component d e σ F h g).obj x)
      let m := (a.symm.trans r.homEquiv).trans b
      have eq : (fun f : T.obj ⟶ X => t ≫ F.map f) = m := by
        funext f
        have p := r.homEquiv_comp (a.symm f) (𝟙 T)
        rw [Category.id_comp] at p
        exact congrArg b p.symm
      rw [eq]
      exact m.bijective
    · have a (f : T.obj ⟶ X) : f = 0 := orth f (fun p => hx (p.symm.trans T.property))
      have b (f : Y.obj ⟶ F.obj X) : f = 0 :=
        orth' f (fun p => hx (σ.injective ((h X).symm.trans (p.symm.trans Y.property))))
      exact ⟨fun f l _ => (a f).trans (a l).symm, fun l => ⟨0,(b _).trans (b l).symm⟩⟩
  refine { homEquiv := fun {X} => Equiv.ofBijective _ (bij X), homEquiv_comp := ?_ }
  intro X X' f l
  change t ≫ F.map (l ≫ f) = (t ≫ F.map l) ≫ F.map f
  rw [F.map_comp, Category.assoc]

include orth orth' in
/-- A homogeneous functor has a right adjoint if each `F_g` does. -/
theorem isLeftAdjoint (localAdj : ∀ g, (component d e σ F h g).IsLeftAdjoint) :
    F.IsLeftAdjoint := by
  apply Functor.isLeftAdjoint_of_rightAdjointObjIsDefined_eq_top
  funext W
  apply propext
  refine ⟨fun _ => trivial, fun _ => ?_⟩
  let g := σ.symm (e W)
  let V : (fiber e (σ g)).FullSubcategory := ⟨W,(σ.apply_symm_apply (e W)).symm⟩
  let A := component d e σ F h g
  let : A.IsLeftAdjoint := localAdj g
  let r := (Adjunction.ofIsLeftAdjoint A).representableBy V
  exact (representableBy d e σ F h orth orth' V _ r).isRepresentable

include orth orth' in
/-- A homogeneous functor has a left adjoint if each `F_g` does. -/
theorem isRightAdjoint (localAdj : ∀ g, (component d e σ F h g).IsRightAdjoint) :
    F.IsRightAdjoint := by
  apply Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
  funext W
  apply propext
  refine ⟨fun _ => trivial, fun _ => ?_⟩
  let g := σ.symm (e W)
  let V : (fiber e (σ g)).FullSubcategory := ⟨W,(σ.apply_symm_apply (e W)).symm⟩
  let A := component d e σ F h g
  let : A.IsRightAdjoint := localAdj g
  let r := (Adjunction.ofIsRightAdjoint A).corepresentableBy V
  exact (corepresentableBy d e σ F h orth orth' V _ r).isCorepresentable

end Components

section Linear
variable (k : Type*) [Field k] {C D : Type*} [Category* C] [Category* D]
  [Preadditive C] [Preadditive D] [Linear k C] [Linear k D] {G L : Type*}

/-- Orthogonal finite semisimple components suffice for both adjoints of a
linear functor covering a bijection of the indexing sets. -/
theorem adjoints (d : C → G) (e : D → L) (σ : G ≃ L) (F : C ⥤ D)
    [F.Additive] [F.Linear k] (h : ∀ X, e (F.obj X) = σ (d X))
    (orth : ∀ {X Y : C} (f : X ⟶ Y), d X ≠ d Y → f = 0)
    (orth' : ∀ {X Y : D} (f : X ⟶ Y), e X ≠ e Y → f = 0)
    (c : ∀ g, FiniteModel k (fiber d g).FullSubcategory)
    (b : ∀ l, FiniteModel k (fiber e l).FullSubcategory) :
    F.IsLeftAdjoint ∧ F.IsRightAdjoint := by
  have both (g : G) := (c g).adjoints (b (σ g)) (component d e σ F h g)
  exact ⟨isLeftAdjoint d e σ F h orth orth' (fun g => (both g).1),
    isRightAdjoint d e σ F h orth orth' (fun g => (both g).2)⟩

end Linear

section Tensor
variable (k : Type*) [Field k] {H G : Type*} [Category* H] [MonoidalCategory H]
  [Preadditive H] [Linear k H] [MonoidalPreadditive H] [MonoidalLinear k H] [Group G]
  (d : H → G) (mul : ∀ X Y, d (X ⊗ Y) = d X * d Y)
  (orth : ∀ {X Y : H} (f : X ⟶ Y), d X ≠ d Y → f = 0)
  (models : ∀ g, FiniteModel k (fiber d g).FullSubcategory)

include mul orth models in
/-- The adjoints of `(-) ⊗ X` are obtained on each component by shifting
the degree from `g` to `g · d(X)⁻¹`. No ambient rigidity is assumed. -/
theorem tensorRight_adjoints (X : H) :
    (tensorRight X).IsLeftAdjoint ∧ (tensorRight X).IsRightAdjoint :=
  adjoints k d d (Equiv.mulRight (d X)) (tensorRight X) (fun Y => mul Y X) orth orth models models

include mul orth models in
/-- The two adjoints of `X ⊗ (-)` similarly use the component `d(X)⁻¹ · g`. -/
theorem tensorLeft_adjoints (X : H) :
    (tensorLeft X).IsLeftAdjoint ∧ (tensorLeft X).IsRightAdjoint :=
  adjoints k d d (Equiv.mulLeft (d X)) (tensorLeft X) (mul X) orth orth models models

end Tensor
end CatLib.GradedAdjoints

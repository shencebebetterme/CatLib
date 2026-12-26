/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 12:16:28 +08:00
-/
module

public import CatLib.TensorCategory.Equivariantization.Coherence
public import Mathlib.CategoryTheory.Monad.Adjunction

/-! # Strict monadicity of equivariant objects

Chen, Lemma 4.3. The forgetful functor strictly creates split
coequalizers. The group need not be finite once a left adjoint exists.
-/

@[expose] public section
noncomputable section
namespace CatLib.EquivariantObject
open CategoryTheory CategoricalGroupAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {G C : Type*} [Group G] [Category* C] [CategoricalGroupAction G C]

section
variable {P Q : EquivariantObject G C} {X : C}
    (f k : P ⟶ Q) (a : Q.obj ⟶ X) (i : X ⟶ Q.obj) (s : Q.obj ⟶ P.obj)
    (eq : f.hom ≫ a = k.hom ≫ a) (ai : i ≫ a = 𝟙 X)
    (sf : s ≫ f.hom = 𝟙 Q.obj) (sk : s ≫ k.hom = a ≫ i)
include eq ai sf sk

omit ai in
private theorem desc_comm (g : G) :
    (act C g).map a ≫ (act C g).map i ≫ (Q.u g).hom ≫ a = (Q.u g).hom ≫ a := by
  rw [← Category.assoc,← Functor.map_comp,← sk,Functor.map_comp,Category.assoc,
    ← k.comm_assoc,← eq,f.comm_assoc,← Category.assoc,← Functor.map_comp,sf,
    (act C g).map_id,Category.id_comp]

omit ai in
private theorem inv_comm (g : G) :
    a ≫ i ≫ (Q.u g).inv ≫ (act C g).map a = (Q.u g).inv ≫ (act C g).map a := by
  have e (u : P ⟶ Q) : u.hom ≫ (Q.u g).inv = (P.u g).inv ≫ (act C g).map u.hom := by
    apply (cancel_epi (P.u g).hom).mp
    rw [u.comm_assoc,Iso.hom_inv_id_assoc, Iso.hom_inv_id,Category.comp_id]
  rw [← Category.assoc,← sk,Category.assoc,← Category.assoc k.hom,e,
    Category.assoc,← Functor.map_comp,← eq,Functor.map_comp,← Category.assoc (P.u g).inv,
    ← e,← Category.assoc,← Category.assoc,sf,Category.id_comp]

def descIso (g : G) : (act C g).obj X ≅ X where
  hom := (act C g).map i ≫ (Q.u g).hom ≫ a
  inv := i ≫ (Q.u g).inv ≫ (act C g).map a
  hom_inv_id := by
    rw [Category.assoc,Category.assoc,inv_comm f k a i s eq sf sk,
      Iso.hom_inv_id_assoc,← Functor.map_comp,ai,(act C g).map_id]
  inv_hom_id := by
    rw [Category.assoc,Category.assoc,desc_comm f k a i s eq sf sk,
      Iso.inv_hom_id_assoc,ai]

def descObject : EquivariantObject G C where
  obj := X
  u := descIso f k a i s eq ai sf sk
  mul g l := by
    let : IsSplitEpi a := ⟨⟨⟨i,ai⟩⟩⟩
    apply (cancel_epi ((act C g).map ((act C l).map a))).mp
    dsimp only [descIso]
    rw [← Category.assoc,← Functor.map_comp, desc_comm f k a i s eq sf sk,
      Functor.map_comp, Category.assoc,desc_comm f k a i s eq sf sk,
      ← Category.assoc,Q.mul,Category.assoc]
    erw [(mulIso C g l).hom.naturality_assoc a]
    exact (congrArg ((mulIso C g l).hom.app Q.obj ≫ ·)
      (desc_comm f k a i s eq sf sk (g*l))).symm

end
variable {L : C ⥤ EquivariantObject G C} (adj : L ⊣ forget G C)
local notation "K" => Monad.comparison adj

/-- Recover the action on the actual underlying object of an algebra. -/
def recoverAlgebra (Y : adj.toMonad.Algebra) : EquivariantObject G C :=
  descObject (adj.counit.app (L.obj Y.A)) (L.map Y.a) Y.a (adj.unit.app Y.A)
    (adj.unit.app (L.obj Y.A).obj) Y.assoc Y.unit
    (adj.right_triangle_components (L.obj Y.A)) (adj.unit.naturality Y.a).symm

theorem recover_comparison (Y : EquivariantObject G C) : recoverAlgebra adj ((K).obj Y) = Y := by
  have e : (recoverAlgebra adj ((K).obj Y)).u = Y.u := by
    funext g
    apply Iso.ext
    change (act C g).map (adj.unit.app Y.obj) ≫ _ ≫ (adj.counit.app Y).hom = _
    erw [(adj.counit.app Y).comm,← Category.assoc,← Functor.map_comp,
      show adj.unit.app Y.obj ≫ (adj.counit.app Y).hom = 𝟙 _ from adj.right_triangle_components Y,
      (act C g).map_id,Category.id_comp]
    rfl
  have ext {X : C} {u v : ∀ g : G, (act C g).obj X ≅ X} {p q} (eq : u = v) :
      EquivariantObject.mk X u p = EquivariantObject.mk X v q := by cases eq; rfl
  exact ext e

theorem comparison_recover (Y : adj.toMonad.Algebra) : (K).obj (recoverAlgebra adj Y) = Y := by
  let p : L.obj Y.A ⟶ recoverAlgebra adj Y :=
    ⟨Y.a,fun g => (desc_comm (adj.counit.app (L.obj Y.A)) (L.map Y.a) Y.a (adj.unit.app Y.A)
      (adj.unit.app (L.obj Y.A).obj) Y.assoc (adj.right_triangle_components (L.obj Y.A))
      (adj.unit.naturality Y.a).symm g).symm⟩
  have e : adj.counit.app (recoverAlgebra adj Y) = p := by
    apply (adj.homEquiv Y.A (recoverAlgebra adj Y)).injective
    exact (adj.right_triangle_components (recoverAlgebra adj Y)).trans Y.unit.symm
  have u : ((K).obj (recoverAlgebra adj Y)).a = Y.a := congrArg Hom.hom e
  have ext {X : C} {u v : adj.toMonad.obj X ⟶ X} {p q r s} (eq : u = v) :
      Monad.Algebra.mk (T := adj.toMonad) X u p q = Monad.Algebra.mk X v r s := by cases eq; rfl
  exact ext u

/-- The comparison is bijective on objects, without passing to
isomorphism classes. -/
theorem comparison_bijective : Function.Bijective (K).obj :=
  ⟨(show Function.LeftInverse (recoverAlgebra adj) (K).obj from recover_comparison adj).injective,
   (show Function.RightInverse (recoverAlgebra adj) (K).obj from comparison_recover adj).surjective⟩

/-- Algebra maps are precisely the intertwiners. -/
def comparisonFullFaithful : (K).FullyFaithful where
  preimage {X Y} f :=
    { hom := f.f
      comm := fun g => by
        have ex : (act C g).map (adj.unit.app X.obj) ≫ ((L.obj X.obj).u g).hom ≫
            (adj.counit.app X).hom = (X.u g).hom := by
          erw [(adj.counit.app X).comm,← Category.assoc,← Functor.map_comp,
            show adj.unit.app X.obj ≫ (adj.counit.app X).hom = 𝟙 _ from adj.right_triangle_components X,
            (act C g).map_id,Category.id_comp]
          rfl
        have h : (L.map f.f).hom ≫ (adj.counit.app Y).hom = (adj.counit.app X).hom ≫ f.f := f.h
        erw [← ex,Category.assoc,Category.assoc,← h,(L.map f.f).comm_assoc,
          ← Category.assoc,← Functor.map_comp]
        have n : adj.unit.app X.obj ≫ (L.map f.f).hom = f.f ≫ adj.unit.app Y.obj :=
          (adj.unit.naturality f.f).symm
        erw [n,Functor.map_comp,Category.assoc,(adj.counit.app Y).comm,← Category.assoc
          ((act C g).map (adj.unit.app Y.obj)),← Functor.map_comp,
          show adj.unit.app Y.obj ≫ (adj.counit.app Y).hom = 𝟙 _ from adj.right_triangle_components Y,
          (act C g).map_id,Category.id_comp]
        rfl }
  map_preimage _ := Monad.Algebra.Hom.ext rfl
  preimage_map _ := Hom.ext rfl

/-- Strict monadicity in the sense of a bijective-on-objects fully
faithful comparison, for every choice of the adjunction. -/
theorem strict_comparison : Function.Bijective (K).obj ∧ (K).Full ∧ (K).Faithful :=
  ⟨comparison_bijective adj,(comparisonFullFaithful adj).full,(comparisonFullFaithful adj).faithful⟩

end CatLib.EquivariantObject

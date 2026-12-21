/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 02:31:57 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.OrthogonalSum.Families
public import CatLib.CategoryTheory.Linear.AdditiveEnvelope
public import Mathlib.CategoryTheory.Abelian.Transfer

/-! # Abelian structure on the matrix envelope of an orthogonal sum -/
@[expose] public section
noncomputable section
namespace CatLib.OrthogonalSum
open CategoryTheory Category Limits
open scoped Classical ZeroObject
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
variable {I D : Type*} [Category* D] [Abelian D]

instance (i : I) : (val D i).Full where
  map_surjective {X Y} f := by
    refine ⟨ObjectProperty.homMk (Discrete.natTrans fun j =>
      if h : j.as = i then (by cases j; subst_vars; exact f) else 0),?_⟩
    change (if h : i = i then _ else _) = _
    simp

theorem retract (X : Families I D) (i : I) :
    ∃ (p : X ⟶ (single D i).obj ((val D i).obj X))
      (a : (single D i).obj ((val D i).obj X) ⟶ X),
      a ≫ p = 𝟙 _ ∧ (val D i).map (p ≫ a) = 𝟙 _ := by
  let e := (diagonal D i).app ((val D i).obj X)
  obtain ⟨p,h⟩ := (val D i).map_surjective (X := X)
    (Y := (single D i).obj ((val D i).obj X)) e.inv
  obtain ⟨a,b⟩ := (val D i).map_surjective (X := (single D i).obj ((val D i).obj X))
    (Y := X) e.hom
  refine ⟨p,a,ext_single i _ _ ?_,?_⟩
  · rw [Functor.map_comp,b,h,CategoryTheory.Functor.map_id,e.hom_inv_id]
    rfl
  · rw [Functor.map_comp,h,b,e.inv_hom_id]
    rfl

theorem generated (X : Families I D) :
    ∃ (n : ℕ) (s : Fin n → OrthogonalSum (fun _ : I => D)),
      Nonempty ((⨁ fun i => (place I D).obj (s i)) ≅ X) := by
  obtain ⟨s,r⟩ := X.property
  let t := (Fintype.equivFin s).symm
  let d := fun i => (t i).val
  let W (i : Fin (Fintype.card s)) : OrthogonalSum (fun _ : I => D) :=
    ⟨d i,(val D (d i)).obj X⟩
  choose p a b e using fun i => retract X (d i)
  refine ⟨_,W,⟨⟨biproduct.desc a,biproduct.lift p,?_,?_⟩⟩⟩
  · apply biproduct.hom_ext'
    intro j
    apply biproduct.hom_ext
    intro l
    erw [comp_id,biproduct.ι_desc_assoc,assoc,biproduct.lift_π]
    by_cases h : j = l
    · subst l
      rw [biproduct.ι_π_self]
      exact b j
    · rw [biproduct.ι_π_ne _ h]
      exact ext_single (d j) _ _ ((off (d l) (d j) _ (fun u => h (t.injective (Subtype.ext u)))).eq_of_tgt _ _)
  · rw [biproduct.lift_desc]
    apply (bounded I D).obj.ι.map_injective
    ext ⟨j⟩
    by_cases h : j ∈ s
    · obtain ⟨l,q⟩ := t.surjective ⟨j,h⟩
      have w : d l = j := congrArg Subtype.val q
      subst j
      change (val D (d l)).map (∑ x, p x ≫ a x) = (val D (d l)).map (𝟙 X)
      rw [Functor.map_sum,CategoryTheory.Functor.map_id,Finset.sum_eq_single l,e]
      · intro m _ hm
        rw [Functor.map_comp,(off (d m) (d l) _ (fun u => hm (t.injective (Subtype.ext u.symm)))).eq_of_tgt
          ((val D (d l)).map (p m)) 0,zero_comp]
      · simp
    · exact (r j h).eq_of_src _ _

universe u
variable (I : Type u) (D : Type (u+1)) [Category.{u} D] [Abelian D]

def comparison : Mat_ (OrthogonalSum (fun _ : I => D)) ≌ Families I D :=
  AdditiveEnvelope.equivalenceOfGenerators (place I D) (Functor.FullyFaithful.ofFullyFaithful _) generated

@[instance_reducible] def abelian : Abelian (Mat_ (OrthogonalSum (fun _ : I => D))) := by
  letI : HasFiniteProducts (Mat_ (OrthogonalSum (fun _ : I => D))) :=
    ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence (comparison I D).functor⟩
  exact abelianOfEquivalence (comparison I D).functor

end CatLib.OrthogonalSum

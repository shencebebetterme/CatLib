/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 02:33:48 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.OrthogonalSum.Envelope
public import CatLib.CategoryTheory.Abelian.Topologizing.Exact

/-! # The summands of the additive envelope -/
@[expose] public section
noncomputable section
namespace CatLib.OrthogonalSum
open CategoryTheory Category Limits
open scoped Classical ZeroObject
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
universe u
variable {I : Type u} {D : Type (u+1)} [Category.{u} D] [Abelian D]
attribute [local instance] abelian
open Topologizing

abbrev Total (I : Type u) (D : Type (u+1)) [Category.{u} D] [Abelian D] :=
  Mat_ (OrthogonalSum (fun _ : I => D))

abbrev insertAt (D : Type (u+1)) [Category.{u} D] [Abelian D] (i : I) : D ⥤ Total I D :=
  inclusion (fun _ : I => D) i ⋙ Mat_.embedding _

instance : (comparison I D).functor.Additive := inferInstanceAs (Mat_.lift (place I D)).Additive

local instance : (bounded I D).obj.ι.PreservesMonomorphisms :=
  (bounded I D).obj.preservesMonomorphisms_ι_of_isNormalEpiCategory

local instance : (bounded I D).obj.ι.PreservesEpimorphisms :=
  (bounded I D).obj.preservesEpimorphisms_ι_of_isNormalMonoCategory

abbrev readAt (D : Type (u+1)) [Category.{u} D] [Abelian D] (i : I) : Total I D ⥤ D :=
  (comparison I D).functor ⋙ val D i

def part (D : Type (u+1)) [Category.{u} D] [Abelian D] (i : I) : Topologizing (Total I D) where
  obj X := ∀ j, j ≠ i → IsZero ((readAt D j).obj X)
  zero j _ := (readAt D j).map_isZero (isZero_zero _)
  sub f _ h j e := (IsZero.iff_id_eq_zero _).mpr <|
    (cancel_mono ((readAt D j).map f)).mp ((h j e).eq_of_tgt _ _)
  quot f _ h j e := (IsZero.iff_id_eq_zero _).mpr <|
    (cancel_epi ((readAt D j).map f)).mp ((h j e).eq_of_src _ _)
  sum {X Y} h k j a := by
    apply (IsZero.iff_id_eq_zero _).mpr
    rw [← (readAt D j).map_id,← biprod.total,Functor.map_add,Functor.map_comp,Functor.map_comp,
      (h j a).eq_of_tgt ((readAt D j).map biprod.fst) 0,
      (k j a).eq_of_tgt ((readAt D j).map biprod.snd) 0,zero_comp,zero_comp,add_zero]

def compareAt (i : I) (X : D) :
    (comparison I D).functor.obj ((insertAt D i).obj X) ≅ (single D i).obj X :=
  (Mat_.embeddingLiftIso (place I D)).app ⟨i,X⟩

theorem inserted (i : I) (X : D) : (part D i).obj ((insertAt D i).obj X) :=
  fun j h => (off i j X h).of_iso ((val D j).mapIso (compareAt i X))

theorem represent {i : I} {X : Total I D} (p : (part D i).obj X) :
    ∃ V, Nonempty ((insertAt D i).obj V ≅ X) := by
  let F := (comparison I D).functor
  obtain ⟨a,b,t,e⟩ := retract (F.obj X) i
  have u : a ≫ b = 𝟙 _ := by
    ext ⟨j⟩
    by_cases h : j = i
    · subst j; exact e
    · exact (p j h).eq_of_src _ _
  exact ⟨_,⟨F.preimageIso (compareAt i _ ≪≫ ⟨b,a,t,u⟩)⟩⟩

theorem decompose (I : Type u) (D : Type (u+1)) [Category.{u} D] [Abelian D] :
    Decomposition (part (I := I) D) where
  separated {i j} h X p q := by
    apply (IsZero.iff_id_eq_zero _).mpr
    apply (comparison I D).functor.map_injective
    ext ⟨l⟩
    by_cases a : l = i
    · subst l; exact (q i h).eq_of_src _ _
    · exact (p l a).eq_of_src _ _
  total X := by
    let e := Mat_.isoBiproductEmbedding X
    have t : Span (part D) (⨁ fun i => (Mat_.embedding _).obj (X.X i)) := by
      unfold Span
      rw [← biproduct.total]
      apply Supported.sum
      intro i _
      exact Supported.single (X.X i).degree ⟨_,inserted (X.X i).degree (X.X i).obj,_,_,rfl⟩
    simpa only [Span,Iso.hom_inv_id] using t.through e.hom e.inv

end CatLib.OrthogonalSum

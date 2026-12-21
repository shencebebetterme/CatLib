/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 01:21:25 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Topologizing.Projections
public import CatLib.CategoryTheory.Abelian.SerreSubcategory

/-! # Intersections, inverse images and additive images of spans -/
@[expose] public section
noncomputable section
namespace CatLib.Topologizing
open CategoryTheory Category Limits
open scoped ZeroObject
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
variable {M : Type*} [Category* M] [Abelian M] {X Y Z : M}

variable {ι : Type*} {P : ι → Topologizing M}

instance (Q : Topologizing M) : Q.obj.IsClosedUnderFiniteProducts := by
  have : Q.obj.IsClosedUnderBinaryProducts := by
    apply ObjectProperty.IsClosedUnderLimitsOfShape.mk'
    rintro _ ⟨G,hG⟩
    let X := G.obj ⟨WalkingPair.left⟩
    let Y := G.obj ⟨WalkingPair.right⟩
    let e : limit G ≅ X ⊞ Y := HasLimit.isoOfNatIso (diagramIsoPair G) ≪≫ (biprod.isoProd X Y).symm
    exact Q.sub e.hom (Q.sum (hG ⟨.left⟩) (hG ⟨.right⟩))
  exact ObjectProperty.IsClosedUnderFiniteProducts.mk'

def inter (A B : Topologizing M) : Topologizing M where
  obj X := A.obj X ∧ B.obj X
  zero := ⟨A.zero,B.zero⟩
  sub f _ h := ⟨A.sub f h.1,B.sub f h.2⟩
  quot f _ h := ⟨A.quot f h.1,B.quot f h.2⟩
  sum h t := ⟨A.sum h.1 t.1,B.sum h.2 t.2⟩

def Nontrivial (A : Topologizing M) : Prop := ∃ X, A.obj X ∧ ¬ IsZero X

variable {N : Type*} [Category* N] [Abelian N] (F : M ⥤ N) [F.Additive]

attribute [local instance] preservesBinaryBiproducts_of_preservesBinaryProducts

def pull (Q : Topologizing N) [F.PreservesMonomorphisms] [F.PreservesEpimorphisms] :
    Topologizing M where
  obj X := Q.obj (F.obj X)
  zero := Q.of_zero (F.map_isZero (isZero_zero M))
  sub f _ h := Q.sub (F.map f) h
  quot f _ h := Q.quot (F.map f) h
  sum {X Y} h t := Q.sub (F.mapBiprod X Y).hom (Q.sum h t)

theorem Span.map {κ : Type*} {Q : κ → Topologizing N} (h : Span P X)
    (k : ∀ i A, (P i).obj A → Span Q (F.obj A)) : Span Q (F.obj X) := by
  obtain ⟨s,u,p,e⟩ := h
  have t := congrArg (fun f => F.map f) e
  rw [F.map_sum,F.map_id] at t
  unfold Span
  rw [← t]
  apply Supported.sum
  intro i m
  obtain ⟨A,w,a,b,v⟩ := p i m
  rw [← v,F.map_comp]
  exact (k i A w).through _ _

theorem of_sum (Q : Topologizing M) {s : Finset ι}
    {u : ι → (X ⟶ X)} (t : ∑ i ∈ s, u i = 𝟙 X) (p : ∀ i ∈ s, Q.Through (u i)) :
    Q.obj X := by
  refine through_id.mp ?_
  rw [← t]
  clear t
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Q.through_zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (p i (Finset.mem_insert_self _ _)).add (ih fun j m => p j (Finset.mem_insert_of_mem m))

end CatLib.Topologizing

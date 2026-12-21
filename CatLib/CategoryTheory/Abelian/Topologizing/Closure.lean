/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 01:19:21 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Topologizing.Span

/-! # A sum of disjoint topologizing subcategories is topologizing -/
@[expose] public section
noncomputable section
namespace CatLib.Topologizing
open CategoryTheory Category Limits
open scoped ZeroObject
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
variable {M : Type*} [Category* M] [Abelian M] {X Y Z : M}

variable {ι : Type*} {P : ι → Topologizing M}

variable {f : X ⟶ Y}

theorem Separated.of_mono (d : Separated P) (a : Y ⟶ Z) [Mono a]
    (h : Supported P (f ≫ a)) : Supported P f := by
  obtain ⟨s,u,p,e⟩ := h
  have t := d.independent s (fun i => u i ≫ cokernel.π a)
    (fun i m => (p i m).comp _) (by rw [← Preadditive.sum_comp,e,assoc,cokernel.condition,comp_zero])
  choose! v hv using fun i m => show ∃ w : X ⟶ Y, w ≫ a = u i from
    ⟨Abelian.monoLift a _ (t i m),Abelian.monoLift_comp _ _ _⟩
  refine ⟨s,v,fun i m => Through.of_mono a (by rw [hv i m]; exact p i m),?_⟩
  apply (cancel_mono a).mp
  rw [Preadditive.sum_comp,← e]
  exact Finset.sum_congr rfl hv

theorem Separated.of_epi (d : Separated P) (a : Z ⟶ X) [Epi a]
    (h : Supported P (a ≫ f)) : Supported P f := by
  obtain ⟨s,u,p,e⟩ := h
  have t := d.independent s (fun i => kernel.ι a ≫ u i)
    (fun i m => (p i m).pre _) (by rw [← Preadditive.comp_sum,e,kernel.condition_assoc,zero_comp])
  choose! v hv using fun i m => show ∃ w : X ⟶ Y, a ≫ w = u i from
    ⟨Abelian.epiDesc a _ (t i m),Abelian.comp_epiDesc _ _ _⟩
  refine ⟨s,v,fun i m => Through.of_epi a (by rw [hv i m]; exact p i m),?_⟩
  apply (cancel_epi a).mp
  rw [Preadditive.comp_sum,← e]
  exact Finset.sum_congr rfl hv

def join (P : ι → Topologizing M) (d : Separated P) : Topologizing M where
  obj := Span P
  zero := Span.zero
  sum := Span.biprod
  sub f _ h := d.of_mono f (by rw [id_comp]; simpa using Supported.pre h f)
  quot f _ h := d.of_epi f (by rw [comp_id]; simpa using Supported.comp h f)

theorem join_le (d : Separated P) (Q : Topologizing M) (h : ∀ i, (P i).obj ≤ Q.obj) :
    (join P d).obj ≤ Q.obj := by
  rintro X ⟨s,u,p,e⟩
  suffices Q.Through (∑ i ∈ s, u i) from through_id.mp (e ▸ this)
  clear e
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Q.through_zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    obtain ⟨A,v,a,b,w⟩ := p i (Finset.mem_insert_self _ _)
    exact Through.add ⟨A,h i _ v,a,b,w⟩ (ih fun j m => p j (Finset.mem_insert_of_mem m))

theorem exists_overlap (Q : Topologizing M) (h : Span P X) (v : Q.obj X) (n : ¬IsZero X) :
    ∃ i A, Q.obj A ∧ (P i).obj A ∧ ¬IsZero A := by
  by_contra! e
  obtain ⟨s,u,p,t⟩ := h
  apply n
  apply (Limits.IsZero.iff_id_eq_zero _).mpr
  rw [← t]
  apply Finset.sum_eq_zero
  intro i m
  have w := e i _ (Q.quot (factorThruImage (u i)) v) (p i m).image
  exact (image.fac (u i)).symm.trans (by rw [w.eq_of_src (image.ι _) 0,comp_zero])

end CatLib.Topologizing

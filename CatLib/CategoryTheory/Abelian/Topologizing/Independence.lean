/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 01:18:05 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Topologizing.Factors

/-! # Independence of morphisms through disjoint topologizing subcategories -/
@[expose] public section
noncomputable section
namespace CatLib.Topologizing
open CategoryTheory Category Limits
open scoped ZeroObject
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
variable {M : Type*} [Category* M] [Abelian M] {X Y Z : M}

def Separate (P Q : Topologizing M) : Prop := ∀ X, P.obj X → Q.obj X → IsZero X

theorem Separate.symm {P Q : Topologizing M} (h : Separate P Q) : Separate Q P :=
  fun X q p => h X p q

theorem Separate.zero {P Q : Topologizing M} (h : Separate P Q)
    (f : X ⟶ Y) (p : P.obj X) (q : Q.Through f) : f = 0 := by
  have t := h _ (P.quot (factorThruImage f) p) q.image
  exact (image.fac f).symm.trans (by rw [t.eq_of_src (image.ι f) 0,comp_zero])

variable {ι : Type*} {P : ι → Topologizing M}
def Separated (P : ι → Topologizing M) : Prop := ∀ ⦃i j : ι⦄, i ≠ j → Separate (P i) (P j)

/-- Kill one summand on the kernel of its image projection. All remaining
summands then descend to that image, where separation forces them to vanish. -/
theorem Separated.independent (d : Separated P) (s : Finset ι)
    (f : ι → (X ⟶ Y)) (h : ∀ i ∈ s, (P i).Through (f i)) (e : ∑ i ∈ s, f i = 0) :
    ∀ i ∈ s, f i = 0 := by
  classical
  induction s using Finset.induction_on generalizing X with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi] at e
    let p := factorThruImage (f i)
    let k := kernel.ι p
    have t : k ≫ f i = 0 := by
      refine (congrArg (fun a => k ≫ a) (image.fac (f i))).symm.trans ?_
      rw [← assoc,show k ≫ factorThruImage (f i) = 0 from kernel.condition p,
        zero_comp]
    have u : ∀ j ∈ s, k ≫ f j = 0 := by
      apply ih (fun j => k ≫ f j) (fun j hj => (h j (Finset.mem_insert_of_mem hj)).pre k)
      have a := congrArg (fun g => k ≫ g) e
      rw [Preadditive.comp_add,t,zero_add,comp_zero,Preadditive.comp_sum] at a
      exact a
    have w : ∀ j ∈ s, f j = 0 := by
      intro j hj
      let b := Abelian.epiDesc p (f j) (u j hj)
      have a : p ≫ b = f j := Abelian.comp_epiDesc _ _ _
      have v : (P j).Through b :=
        Through.of_epi p (a.symm ▸ h j (Finset.mem_insert_of_mem hj))
      have z := d (show i ≠ j from fun t => hi (t.symm ▸ hj)) |>.zero b
        (h i (Finset.mem_insert_self _ _)).image v
      rw [← a,z,comp_zero]
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | m
    · rwa [Finset.sum_eq_zero w,add_zero] at e
    · exact w j m

theorem Separated.unique (d : Separated P) (s : Finset ι) (f g : ι → (X ⟶ Y))
    (h : ∀ i ∈ s, (P i).Through (f i)) (k : ∀ i ∈ s, (P i).Through (g i))
    (e : ∑ i ∈ s, f i = ∑ i ∈ s, g i) : ∀ i ∈ s, f i = g i := by
  have t := d.independent s (fun i => f i + -g i)
    (fun i hi => (h i hi).add (k i hi).neg)
    (by rw [Finset.sum_add_distrib,Finset.sum_neg_distrib,e,add_neg_cancel])
  exact fun i hi => sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact t i hi)

end CatLib.Topologizing

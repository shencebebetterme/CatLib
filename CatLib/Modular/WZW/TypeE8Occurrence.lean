/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 22:07:52 +08:00
-/
module

public import CatLib.Modular.WZW.TypeE8Pairing

/-! # Detecting labels of an E₈ adjoint row by highest vectors

A highest vector with a label in the closed alcove projects nontrivially
to at least one summand. For a simple summand its label is forced by
uniqueness of the highest line. For the outer summand linkage forces
the folded label, even when that summand is not simple.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeE8.Row
open DynkinType CategoryTheory MonoidalCategory Limits QuantumGroup QuantumGroup.Lusztig
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {k : ℕ} {hk : 2 ≤ k} {a : Weight E₈ k} (r : Row hk a)
local notation "K" => le_trans (by decide : 1 ≤ 2) hk
local notation "T" => a.integrableModule ⊗ Weight.integrableModule (adjoint hk)

theorem exists_projection_ne {u : (T).obj.obj.V} (hu : u ≠ 0) :
    ∃ i, (r.iso.hom ≫ biproduct.π r.obj i).hom.val.hom.hom u ≠ 0 := by
  by_contra! h
  let F := TypeOne.forget (E₈.quantumDatum k) ⋙ FiniteModuleRep.forget ℂ (E₈.restricted k)
  have eq : ∑ j, (r.iso.hom ≫ biproduct.π r.obj j) ≫
      (biproduct.ι r.obj j ≫ r.iso.inv) = 𝟙 (T) := by
    simp only [Category.assoc, ← Preadditive.comp_sum]
    simp_rw [← Category.assoc (biproduct.π r.obj _) (biproduct.ι r.obj _) r.iso.inv]
    rw [← Preadditive.sum_comp,biproduct.total,Category.id_comp,r.iso.hom_inv_id]
  have q := congrArg (fun g : (T) ⟶ (T) => (F.map g).hom u) eq
  rw [F.map_sum,ModuleCat.hom_sum,LinearMap.sum_apply,F.map_id] at q
  apply hu
  refine q.symm.trans (Finset.sum_eq_zero fun j _ => ?_)
  change (biproduct.ι r.obj j ≫ r.iso.inv).hom.val.hom.hom
    ((r.iso.hom ≫ biproduct.π r.obj j).hom.val.hom.hom u) = 0
  rw [h,map_zero]

private theorem ordinary_highest (i : Fin r.n) (e : r.obj i ≅ (r.label i).closedModule (K))
    (x : Weight E₈ (k+2)) {u : (r.obj i).obj.obj.V}
    (h : GradedHighest x.val (r.obj i).obj u) : (r.label i).val = x.val := by
  let y : Weight E₈ (k+2) := ⟨(r.label i).val,(r.label i).property.trans (by omega)⟩
  have ne : e.hom.hom.val.hom.hom u ≠ 0 := by
    intro v
    apply h.ne_zero
    have w := congrArg (fun g : r.obj i ⟶ r.obj i => g.hom.val.hom.hom u) e.hom_inv_id
    change e.inv.hom.val.hom.hom (e.hom.hom.val.hom.hom u) = u at w
    exact w.symm.trans (by rw [v,map_zero])
  have hv : GradedHighest x.val (y.secondModule (K) dualCoxeter_gt_two).obj
      (e.hom.hom.val.hom.hom u) := h.map e.hom.hom ne
  have ht := y.secondVector_highest (K) dualCoxeter_gt_two
  have : Simple (y.secondModule (K) dualCoxeter_gt_two).obj :=
    y.simple_second_underlying (K) dualCoxeter_gt_two
  suffices y.degree = x.degree from congrArg Subtype.val (Weight.degree_injective this)
  rcases le_total (E₈.height y.degree) (E₈.height x.degree) with l|l
  · exact y.eq_of_height_ge_of_factorial (y.second_factorial dualCoxeter_gt_two) ht hv.proj hv.ne_zero l
  · exact (x.eq_of_height_ge_of_factorial (x.second_factorial dualCoxeter_gt_two) hv ht.proj ht.ne_zero l).symm

theorem not_regular (i : Fin r.n) (hi : r.Outer i) :
    ¬ Nonempty (r.obj i ≅ (r.label i).closedModule (K)) := by
  rintro ⟨e⟩
  have u := (r.label i).property
  rw [r.ordinary_highest i e a.adjointSum (r.outer_highest i hi),a.adjointSum_level hi.1] at u
  omega

theorem outer_label (i : Fin r.n) (hi : r.Outer i) : r.label i = closedLabel a :=
  ((r.piece i).resolve_left (r.not_regular i hi)).2.1

theorem label_of_component (x : Weight E₈ (k+1)) (i : Fin r.n)
    {u : (r.obj i).obj.obj.V} (h : GradedHighest x.val (r.obj i).obj u) :
    r.label i = x := by
  let y : Weight E₈ (k+2) := ⟨x.val,x.property.trans (by omega)⟩
  by_cases hi : r.Outer i
  · have hy := y.second_subquotient_of_highest (K) dualCoxeter_gt_two h
    have linked := secondLinked_of_indecomposable (K) dualCoxeter_gt_two adjoint_small (r.ind i)
      a.adjointSum y (r.outer_factor i hi) hy
    have ha := a.adjointSum_level hi.1
    have le : E₈.level y.val ≤ k+1 := x.property
    rw [r.outer_label i hi]
    rcases linked with eq|⟨_,eq⟩|⟨l,_⟩
    · rw [eq] at ha
      omega
    · exact Subtype.ext (add_right_cancel eq)
    · omega
  obtain ⟨e⟩ := r.ordinary i hi
  exact Subtype.ext (r.ordinary_highest i e y h)

theorem label_of_highest (x : Weight E₈ (k+1)) {u : (T).obj.obj.V}
    (h : GradedHighest x.val (T).obj u) : ∃ i, r.label i = x := by
  obtain ⟨i,hi⟩ := r.exists_projection_ne h.ne_zero
  exact ⟨i,r.label_of_component x i (h.map (r.iso.hom ≫ biproduct.π r.obj i).hom hi)⟩

theorem label_of_retract (x : Weight E₈ k)
    (h : Nonempty (Retract x.integrableModule (T))) : ∃ i, r.label i = closedLabel x := by
  obtain ⟨p⟩ := h
  apply r.label_of_highest (closedLabel x) (u := p.i.hom.val.hom.hom x.alcoveVector)
  apply x.alcoveVector_highest.map p.i.hom
  intro e
  apply x.alcoveVector_highest.ne_zero
  have w := congrArg (fun f : x.integrableModule ⟶ x.integrableModule =>
    f.hom.val.hom.hom x.alcoveVector) p.retract
  change p.r.hom.val.hom.hom (p.i.hom.val.hom.hom x.alcoveVector) = x.alcoveVector at w
  exact w.symm.trans (by erw [e,map_zero])

end CatLib.WZW.TypeE8.Row

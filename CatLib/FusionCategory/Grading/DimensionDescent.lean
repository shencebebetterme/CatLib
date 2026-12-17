/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 04:28:37 +08:00
-/
module

public import CatLib.FusionCategory.Grading.PivotalDimension

/-! # Descent of intrinsic graded dimensions through finite covers of simple classes -/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory MonoidalCategory Limits FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {k G : Type*} [Field k] [IsAlgClosed k] [Group G]
    {C : Type*} [Category* C] [FusionCategory k C] [Fintype (SimpleClass C)]
    (γ : FusionGrading k C G)
attribute [local instance] neutralFusionCategory

/-- The intrinsic contribution from the simples of one homogeneous component. -/
def componentNorm (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep) (g : G) : k :=
  ∑ i, if γ.degree i = g then squaredNormOfIso k (s i) else 0

/-- For the tensor subcategory of degree 1, the component sum is its intrinsic dimension. -/
theorem componentNorm_one (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep)
    (t : ∀ i : SimpleClass (γ.Component 1), i.rep ≅ (doubleDual _).obj i.rep) :
    γ.componentNorm s 1 = categoricalDimOfIso k t := by
  unfold componentNorm categoricalDimOfIso
  rw [← Finset.sum_filter, Finset.sum_subtype (p := fun i => γ.degree i = 1) _ (fun x => by simp)]
  let F := (γ.component k C 1).ι
  let := SimpleClass.fintype k (γ.Component 1)
  symm
  refine Fintype.sum_equiv (γ.componentSimpleEquiv 1) _ _ fun i => ?_
  let := γ.simple_underlying i.rep
  let : Simple (F.obj i.rep) := γ.simple_underlying i.rep
  let u := (γ.componentSimpleEquiv 1 i).val
  let e : u.rep ≅ F.obj i.rep := SimpleClass.repOfIso i.rep.obj
  let a := e.symm ≪≫ s u ≪≫ (doubleDual C).mapIso e
  exact (squaredNormOfIso_map k F (t i) a).symm.trans (squaredNormOfIso_congr k e _ _).symm

variable {D : Type*} [Category* D] [FusionCategory k D] [Fintype (SimpleClass D)]
    (F : D ⥤ C) [F.Monoidal] [F.Additive] [F.Linear k] [F.Faithful]
    (label : SimpleClass D → SimpleClass C) (liftIso : ∀ i : SimpleClass D, F.obj i.rep ≅ (label i).rep)

/-- A tensor functor taking simple objects to labelled simples pulls back any
grading, even when its map on simple classes is many-to-one. -/
def pullback : FusionGrading k D G where
  degree a := γ.degree (label a)
  mul_degree a b c hc := by
    change (fusionClassBasis k).repr ((fusionClassBasis k) a * (fusionClassBasis k) b) c ≠ 0 at hc
    rw [fusionClassBasis_mul_coeff] at hc
    have nz : 0 < Module.finrank k (c.rep ⟶ a.rep ⊗ b.rep) := Nat.pos_of_ne_zero (by exact_mod_cast hc)
    obtain ⟨f,hf⟩ := Module.finrank_pos_iff_exists_ne_zero.mp nz
    let e := Functor.Monoidal.μIso F a.rep b.rep
    let u := (liftIso c).inv ≫ F.map f ≫ e.inv ≫ ((liftIso a).hom ⊗ₘ (liftIso b).hom)
    have nu : u ≠ 0 := by
      intro z
      have q : F.map f = 0 := by
        apply (cancel_epi (liftIso c).inv).mp
        apply (cancel_mono (e.inv ≫ ((liftIso a).hom ⊗ₘ (liftIso b).hom))).mp
        simpa [u, Category.assoc] using z
      exact hf (F.map_injective (q.trans (F.map_zero _ _).symm))
    exact γ.tensor_support ((γ.component_simple_rep _ _).mpr rfl)
      ((γ.component_simple_rep _ _).mpr rfl) (label c) ⟨u,nu⟩

omit [Fintype (SimpleClass C)] [Fintype (SimpleClass D)] [F.Faithful] in
include liftIso in
private theorem norm_of_simple_image (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep)
    (t : ∀ i : SimpleClass D, i.rep ≅ (doubleDual D).obj i.rep) (a : SimpleClass D) :
    squaredNormOfIso k (t a) = squaredNormOfIso k (s (label a)) := by
  let u := liftIso a
  let : Simple (F.obj a.rep) := Simple.of_iso u
  let v := u ≪≫ s (label a) ≪≫ (doubleDual C).mapIso u.symm
  exact (squaredNormOfIso_map k F (t a) v).symm.trans (squaredNormOfIso_congr k u _ _)

/-- If every simple downstairs has the same number of simple lifts, both the
component dimension and the total dimension scale by this multiplicity. -/
theorem componentNorm_pullback {I : Type*} [Fintype I] (e : I × SimpleClass C ≃ SimpleClass D)
    (elabel : ∀ j i, label (e (j,i)) = i)
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep)
    (t : ∀ i : SimpleClass D, i.rep ≅ (doubleDual D).obj i.rep) (g : G) :
    (γ.pullback F label liftIso).componentNorm t g = (Fintype.card I : k) * γ.componentNorm s g := by
  have norm (j : I) (i : SimpleClass C) : squaredNormOfIso k (t (e (j,i))) = squaredNormOfIso k (s i) :=
    (norm_of_simple_image F label liftIso s t _).trans (congrArg (fun a => squaredNormOfIso k (s a)) (elabel j i))
  unfold componentNorm
  rw [← e.sum_comp, Fintype.sum_prod_type]
  simp only [pullback, norm, elabel, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

omit [IsAlgClosed k] in
private theorem categoricalDim_sum {E : Type*} [Category* E] [FusionCategory k E] [Fintype (SimpleClass E)]
    (a : ∀ i : SimpleClass E, i.rep ≅ (doubleDual _).obj i.rep) :
    categoricalDimOfIso k a = ∑ i, squaredNormOfIso k (a i) := by
  unfold categoricalDimOfIso
  exact Finset.sum_congr (by ext; simp) fun _ _ => rfl

include liftIso in
/-- The intrinsic self-dual weight descends through a pivotal cover with
a uniform, nonzero number of simple lifts above each simple. -/
theorem categoricalDim_of_pivotalCover [Fintype G] {I : Type*} [Fintype I]
    (e : I × SimpleClass C ≃ SimpleClass D) (elabel : ∀ j i, label (e (j,i)) = i)
    (multiplicity : (Fintype.card I : k) ≠ 0) (faith : γ.IsFaithful) (p : PivotalStructure D)
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep)
    (t : ∀ i : SimpleClass (γ.Component 1), i.rep ≅ (doubleDual _).obj i.rep) :
    categoricalDimOfIso k s = (Fintype.card G : k) * categoricalDimOfIso k t := by
  let δ := γ.pullback F label liftIso
  let t' := simpleDoubleDualIso (C := D) k
  let := SimpleClass.fintype k (δ.Component 1)
  let b := simpleDoubleDualIso (C := δ.Component 1) k
  have : Nonempty I := by
    by_contra hn
    let := not_nonempty_iff.mp hn
    exact multiplicity (by simp)
  have df : δ.IsFaithful := by
    intro g
    obtain ⟨a,ha⟩ := faith g
    exact ⟨e (Classical.arbitrary I,a),by change γ.degree (label _) = g; rw [elabel,ha]⟩
  have total : categoricalDimOfIso k t' = (Fintype.card I : k) * categoricalDimOfIso k s := by
    rw [categoricalDim_sum t', categoricalDim_sum s, ← e.sum_comp, Fintype.sum_prod_type]
    have row (j : I) (i : SimpleClass C) : squaredNormOfIso k (t' (e (j,i))) = squaredNormOfIso k (s i) :=
      (norm_of_simple_image F label liftIso s t' _).trans (congrArg (fun a => squaredNormOfIso k (s a)) (elabel j i))
    simp only [row, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  apply mul_left_cancel₀ multiplicity
  rw [← total, δ.categoricalDim_of_pivotal df p t' b, ← δ.componentNorm_one t' b,
    γ.componentNorm_pullback F label liftIso e elabel s t' 1, γ.componentNorm_one s t]
  ring

end CatLib.FusionGrading


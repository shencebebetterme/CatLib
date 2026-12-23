/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 11:58:49 +08:00
-/
module

public import CatLib.FusionCategory.PrimeDegrees.OrbitDimension
public import CatLib.CategoryTheory.Abelian.SimpleEquivalence

/-! # Conjugacy class sizes in the dimensions of equivariant simples -/

@[expose] public section
noncomputable section
namespace CatLib.CrossedBraiding
open CategoryTheory MonoidalCategory Limits CategoricalGroupAction EquivariantObject
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {G k C : Type*} [Group G] [Fintype G] [Field k] [IsAlgClosed k]
  [Category* C] [FusionCategory k C] [CategoricalGroupAction G C] [TensorGroupAction k G C]
  [Fintype (SimpleClass C)] {γ : FusionGrading k C G} (b : CrossedBraiding γ)

/-- The number of simple constituents of a fixed degree, counted with multiplicity. -/
def degreeLength (γ : FusionGrading k C G) (Y : C) (x : G) : ℕ :=
  ∑ i : SimpleClass C, if γ.degree i = x then Module.finrank k (i.rep ⟶ Y) else 0

omit [Fintype G] in
include b in
theorem degreeLength_conj (Y : EquivariantObject G C) (x g : G) :
    degreeLength γ Y.obj x = degreeLength γ Y.obj (g * x * g⁻¹) := by
  let F := act C g
  let e := SimpleClass.equivOfEquivalence F.asEquivalence
  apply Fintype.sum_equiv e
  intro i
  let a : (e i).rep ≅ F.obj i.rep := SimpleClass.mapRepIso F i
  have d : γ.degree (e i) = g * γ.degree i * g⁻¹ :=
    b.translate g ((γ.component_simple_rep _ i).mpr rfl) (e i)
      ⟨a.hom,fun z => id_nonzero _ (by rw [← a.hom_inv_id,z,zero_comp])⟩
  have l : (i.rep ⟶ Y.obj) ≃ₗ[k] ((e i).rep ⟶ Y.obj) :=
    (LinearEquiv.ofBijective (F.mapLinearMap k) ⟨F.map_injective,F.map_surjective⟩).trans
      (Linear.homCongr k a.symm (Y.u g))
  simp [d,l.finrank_eq]

include b in
theorem class_dvd_length {x : G} {A : C} [Simple A] (hx : γ.component k C x A)
    (Y : EquivariantObject G C) (m : Y.obj ⟶ ⨁ orbit G A) [Mono m] :
    (Subgroup.centralizer {x}).index ∣ ∑ i : SimpleClass C, Module.finrank k (i.rep ⟶ Y.obj) := by
  have supp (g : G) (hg : g ∉ conjugatesOf x) : degreeLength γ Y.obj g = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    split
    · next eq =>
      by_contra nz
      obtain ⟨f,hf⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (Nat.pos_of_ne_zero nz)
      obtain ⟨t,⟨a⟩⟩ := PrimeDegrees.orbit_constituent m i f hf
      have d := b.translate t hx i ⟨a.hom,fun z => id_nonzero _ (by
        rw [← a.hom_inv_id,z,zero_comp])⟩
      exact hg (isConj_iff.mpr ⟨t,d.symm.trans eq⟩)
    · rfl
  refine ⟨degreeLength γ Y.obj x,?_⟩
  calc
    _ = ∑ g : G, degreeLength γ Y.obj g := by
      unfold degreeLength
      rw [Finset.sum_comm]
      simp
    _ = ∑ g ∈ (conjugatesOf x).toFinset, degreeLength γ Y.obj g := by
      exact (Finset.sum_subset (Finset.subset_univ _) fun g _ hg =>
        supp g (by simpa using hg)).symm
    _ = ∑ _g ∈ (conjugatesOf x).toFinset, degreeLength γ Y.obj x := by
      apply Finset.sum_congr rfl
      intro g hg
      have m : g ∈ conjugatesOf x := by simpa using hg
      obtain ⟨t,rfl⟩ := isConj_iff.mp (show IsConj x g from m)
      exact (b.degreeLength_conj Y x t).symm
    _ = _ := by rw [Subgroup.index_centralizer_eq_ncard,Set.ncard_eq_toFinset_card',
      Finset.sum_const,smul_eq_mul]

include b in
/-- A simple of degree x has a simple above its orbit of dimension a
multiple of its own dimension times the conjugacy class size of x. -/
theorem class_multiple [CharZero k] {x : G} {A : C} [Simple A] (hx : γ.component k C x A) :
    ∃ Y : EquivariantObject G C, Simple Y ∧ ∃ n : ℕ,
      fusionFPDim k Y = ↑((Subgroup.centralizer {x}).index * n) * fusionFPDim k A := by
  let V := (induction G C).obj A
  let U := forget G C
  have nz : ¬ IsZero V := by
    intro z
    have eq : inductionπ G A = 0 := (U.map_isZero z).eq_of_src _ _
    exact id_nonzero A (by rw [← inductionι_π G A,eq,comp_zero])
  obtain ⟨Y,s,f,m⟩ := (LocallyFinite.finite_length (k := k) V).exists_simple_mono nz
  let := isTensorFunctor_of_fusion k U
  obtain ⟨n,h⟩ := b.class_dvd_length hx Y (U.map f)
  refine ⟨Y,s,n,?_⟩
  rw [← h]
  exact (fusionFPDim_map k U (fun _ _ => Iso.refl _) (Iso.refl _) Y).symm.trans
    (PrimeDegrees.orbit_sum (k := k) (G := G) (A := A) (U.map f))

end CatLib.CrossedBraiding

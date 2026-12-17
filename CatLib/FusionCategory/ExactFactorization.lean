/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 22:19:41 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.OrderedProduct
public import CatLib.FusionCategory.SubcategoryProduct
public import CatLib.FusionCategory.SubcategoryResolution

/-! # Exact factorizations of fusion categories

Gelaki, arXiv:1603.01568, Lemma 3.7 and Theorem 3.8. The simple-product
criterion quantifies over independent pairs of simple isomorphism classes.
It requires no braiding, and simplicity of all mixed products is a conclusion.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory Limits
open scoped Classical
namespace CatLib.ClosedSimpleClasses
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
  [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "Sub" => ClosedSimpleClasses k C
local notation "u₀" => fusionUnitClass (C := C) k
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts

/-- Every simple is isomorphic to a tensor product in exactly one way up to
isomorphism of each factor. -/
def UniqueSimpleProducts (S T : Sub) : Prop :=
  ∀ i : I, ∃! p : I × I, S.mem p.1 ∧ T.mem p.2 ∧ Nonempty (i.rep ≅ p.1.rep ⊗ p.2.rep)

variable {S T : ClosedSimpleClasses k C}

/-- Gelaki, Lemma 3.7. Mixed tensor products determine their factors. -/
theorem mixed_product_injective (common : ∀ i : I, S.mem i → T.mem i → i = u₀)
    {a b c e : I} (ha : S.mem a) (hb : T.mem b) (hc : S.mem c) (he : T.mem e)
    (f : a.rep ⊗ b.rep ≅ c.rep ⊗ e.rep) : a = c ∧ b = e := by
  let := simple_tensorProduct common ((S.simple_rep a).mpr ha) ((T.simple_rep b).mpr hb)
  have eq := tensorProduct_hom_finrank common ((S.simple_rep a).mpr ha)
    ((T.simple_rep b).mpr hb) ((S.simple_rep c).mpr hc) ((T.simple_rep e).mpr he)
  rw [(Linear.homCongr k (Iso.refl _) f.symm).finrank_eq,
    finrank_endomorphism_simple_eq_one k, finrank_hom_simple_simple k,
    finrank_hom_simple_simple k, ← SimpleClass.of_eq_iff, ← SimpleClass.of_eq_iff,
    SimpleClass.of_rep, SimpleClass.of_rep, SimpleClass.of_rep, SimpleClass.of_rep] at eq
  split_ifs at eq
  simp_all

theorem ExactFactorization.unique (h : S.ExactFactorization T) : S.UniqueSimpleProducts T := by
  intro i
  obtain ⟨a,b,ha,hb,pos⟩ := h.1 i
  let := simple_tensorProduct h.2 ((S.simple_rep a).mpr ha) ((T.simple_rep b).mpr hb)
  obtain ⟨f,nz⟩ := Module.finrank_pos_iff_exists_ne_zero.mp pos
  let := isIso_of_hom_simple nz
  refine ⟨(a,b), ⟨ha,hb,⟨asIso f⟩⟩, ?_⟩
  rintro ⟨c,e⟩ ⟨hc,he,⟨g⟩⟩
  obtain ⟨ac,be⟩ := mixed_product_injective h.2 hc he ha hb (g.symm ≪≫ asIso f)
  exact Prod.ext ac be

omit [Fintype I] in
theorem UniqueSimpleProducts.exactFactorization (h : S.UniqueSimpleProducts T) :
    S.ExactFactorization T := by
  constructor
  · intro i
    obtain ⟨⟨a,b⟩,⟨ha,hb,⟨e⟩⟩,_⟩ := h i
    refine ⟨a,b,ha,hb,Module.finrank_pos_iff_exists_ne_zero.mpr ⟨e.hom,?_⟩⟩
    exact fun z => id_nonzero i.rep (by simpa [z] using e.hom_inv_id.symm)
  · intro i ha hb
    let u := fusionUnitClassRepIso (C := C) k
    have eq : (i,u₀) = (u₀,i) := (h i).unique
      ⟨ha,T.unit,⟨(ρ_ i.rep).symm ≪≫ whiskerLeftIso i.rep u.symm⟩⟩
      ⟨S.unit,hb,⟨(λ_ i.rep).symm ≪≫ whiskerRightIso u.symm i.rep⟩⟩
    exact congrArg Prod.fst eq

/-- Gelaki, Theorem 3.8. -/
theorem exactFactorization_iff (S T : Sub) :
    S.ExactFactorization T ↔ S.UniqueSimpleProducts T :=
  ⟨ExactFactorization.unique, UniqueSimpleProducts.exactFactorization⟩

theorem exactFactorization_iff_dim (S T : Sub) :
    S.ExactFactorization T ↔ (∀ i : I, S.mem i → T.mem i → i = u₀) ∧
      S.fpDim * T.fpDim = fusionGlobalFPDim (C := C) k := by
  rw [ExactFactorization, and_comm, factors_iff_dim]
  refine and_congr_right fun common => ?_
  have dim : (S ⊓ T).fpDim = 1 := by
    rw [fpDim_eq_sum, Finset.sum_eq_single u₀]
    · rw [fusionFPDim_iso k (fusionUnitClassRepIso k), fusionFPDim_unit, one_pow]
    · intro i hi ne
      exact (ne (common i (Finset.mem_filter.mp hi).2.1 (Finset.mem_filter.mp hi).2.2)).elim
    · exact fun miss => (miss (Finset.mem_filter.mpr ⟨Finset.mem_univ _,S.unit,T.unit⟩)).elim
  rw [dim, div_one]

namespace ExactFactorization
variable (h : S.ExactFactorization T)

/-- The label of the product of two simple representatives. -/
def label (p : S.Label × T.Label) : I :=
  @SimpleClass.of _ _ _ _ (simple_tensorProduct h.2
    ((S.simple_rep _).mpr p.1.property) ((T.simple_rep _).mpr p.2.property))

def repIso (p : S.Label × T.Label) :
    (h.label p).rep ≅ p.1.val.rep ⊗ p.2.val.rep :=
  @SimpleClass.repOfIso _ _ _ _ (simple_tensorProduct h.2
    ((S.simple_rep _).mpr p.1.property) ((T.simple_rep _).mpr p.2.property))

/-- The bijection with the Cartesian product of the two sets of labels. -/
def labelEquiv : S.Label × T.Label ≃ I := by
  refine Equiv.ofBijective h.label ⟨?_,?_⟩
  · intro p q eq
    let iso := (h.repIso p).symm ≪≫ eqToIso (congrArg SimpleClass.rep eq) ≪≫ h.repIso q
    obtain ⟨a,b⟩ := mixed_product_injective h.2 p.1.property p.2.property q.1.property q.2.property iso
    exact Prod.ext (Subtype.ext a) (Subtype.ext b)
  · intro i
    obtain ⟨⟨a,b⟩,⟨ha,hb,⟨e⟩⟩,_⟩ := h.unique i
    let p : S.Label × T.Label := (⟨a,ha⟩,⟨b,hb⟩)
    exact ⟨p, by simpa only [SimpleClass.of_rep] using
      (SimpleClass.of_eq_iff.mpr ⟨h.repIso p ≪≫ e.symm⟩)⟩

end ExactFactorization

section Braiding
variable [BraidedCategory C]

/-- The projective centralization assertion in Corollary 3.9 holds already
under the trivial-intersection hypothesis. -/
theorem projective_of_unit_intersection (common : ∀ i : I, S.mem i → T.mem i → i = u₀)
    {A B : C} (ha : S.property A) (hb : T.property B) : ProjectivelyCentralizes k A B := by
  intro X Y _ _ i j _ _
  let := simple_tensorProduct common (S.property.prop_of_mono i ha) (T.property.prop_of_mono j hb)
  obtain ⟨a,e⟩ := endomorphism_simple_eq_smul_id k (doubleBraiding X Y).hom
  have nz : a ≠ 0 := by
    intro z
    rw [z, zero_smul] at e
    exact id_nonzero (X ⊗ Y) (by rw [← (doubleBraiding X Y).hom_inv_id, ← e, zero_comp])
  exact ⟨Units.mk0 a nz, e.symm⟩

end Braiding
end CatLib.ClosedSimpleClasses

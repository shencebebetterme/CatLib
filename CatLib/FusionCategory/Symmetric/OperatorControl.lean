/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:40:54 +08:00
-/
module

public import CatLib.FusionCategory.Symmetric.OperatorTests
public import CatLib.CategoryTheory.Monoidal.OperatorRepresentability

/-! # Controlling all contractions from a finite set of tests

An operator is controlled over B if its contraction with every admissible
test lies in B. To check this, resolve its parameter into simples and
use the finite column tests. Closure under products then only needs
checking on pairs of the finite rows.
-/

@[expose] public section
noncomputable section
namespace CatLib.OperatorSystem.CharacterOver

open CategoryTheory MonoidalCategory OperatorFamily FusionCenter Limits
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable {k K : Type*} [Field k] [Field K] [Algebra k K]
  {C : Type*} [Category* C] [FusionCategory k C] [SymmetricCategory C]
  {W : ℕ → C} {S : OperatorSystem k W} (χ : S.CharacterOver K)
  {X Y Z : C}

local notation "U" => 𝟙_ C

/-- Closing a single parameter with an arbitrary test is always a cup
pairing, by rigidity. The substituted test works for every first slot. -/
theorem cup_test (b : S.space Y) (t : (U) ⟶ X ⊗ Y) :
    ∃ c : S.space (Xᘁ : C), ∀ a : S.space X, χ.cup X a c = χ.pair a.val b.val t := by
  let E := tensorLeftHomEquiv (U) X (Xᘁ) Y
  let f := (ρ_ (Xᘁ : C)).inv ≫ E.symm t
  have e : η_ X (Xᘁ) ≫ X ◁ f = t := by
    apply E.symm.injective
    rw [tensorLeftHomEquiv_symm_coevaluation_comp_whiskerLeft, show f = _ from rfl]
    exact Iso.hom_inv_id_assoc _ _
  refine ⟨⟨_,S.pre b.property f⟩,fun a => ?_⟩
  change χ.eval ((a.val.product (b.val.pre f)).pre _) = _
  rw [pre_product_right, pre_comp, e]
  rfl

variable [IsAlgClosed k] [CharZero k]
    (pos : ∀ i : SimpleClass C, ∃ d : ℕ, symmetricDimension k i.rep = d)
    (B : Subalgebra k K)

local notation "T" i => χ.tests pos i

/-- A test for which all selected row contractions lie in B. -/
def Admissible (b : OperatorFamily W Y) : Prop :=
  ∀ (i : SimpleClass C) (r : S.space i.rep), r ∈ (T i).rows → ∀ t, χ.pair r.val b t ∈ B

/-- An operator with values in B on every admissible test. -/
def Controlled (a : OperatorFamily W X) : Prop :=
  ∀ ⦃Y : C⦄ (b : OperatorFamily W Y), b ∈ S.space _ → χ.Admissible pos B b →
    ∀ t, χ.pair a b t ∈ B

/-- The column tests on simple summands suffice. -/
theorem controlled_of_columns
    (coeff : ∀ i, ∀ z ∈ (T i).coeff, z ∈ B)
    {a : OperatorFamily W X} (ha : a ∈ S.space X)
    (cols : ∀ (i : SimpleClass C) (c : S.space (i.repᘁ : C)), c ∈ (T i).cols →
      ∀ f : i.rep ⟶ X, χ.pair (a.pre f) c.val (η_ i.rep (i.repᘁ)) ∈ B) :
    χ.Controlled pos B a := by
  intro Y b hb vb t
  have simple (i : SimpleClass C) (f : i.rep ⟶ X) (s : (U) ⟶ i.rep ⊗ Y) :
      χ.pair (a.pre f) b s ∈ B := by
    obtain ⟨c,e⟩ := χ.cup_test (⟨b,hb⟩ : S.space Y) s
    rw [← show χ.cup i.rep ⟨_, S.pre ha f⟩ c = χ.pair (a.pre f) b s from e _]
    refine (T i).mem B (coeff i) _ _ trivial ?_ (fun v hv => cols i v hv f)
    intro r hr
    rw [e]
    exact vb i r hr s
  obtain ⟨n,v,⟨e⟩⟩ := (IsMultifusionCategory.semisimple (k := k) X).exists_rep_decomposition
  let V := fun j => (v j).rep
  let ι := fun j => biproduct.ι V j ≫ e.inv
  let π := fun j => e.hom ≫ biproduct.π V j
  have total : ∑ j, π j ≫ ι j = 𝟙 X := by
    simp only [π,ι,Category.assoc, ← Preadditive.comp_sum]
    simp_rw [← Category.assoc (biproduct.π V _)]
    rw [← Preadditive.sum_comp, biproduct.total, Category.id_comp, Iso.hom_inv_id]
  have decomp : t = ∑ j, (t ≫ π j ▷ Y) ≫ ι j ▷ Y := by
    simp only [Category.assoc, ← comp_whiskerRight, ← Preadditive.comp_sum,
      ← sum_whiskerRight, total, id_whiskerRight, Category.comp_id]
  rw [pair, decomp, pre_sum, map_sum]
  apply Subalgebra.sum_mem
  intro j _
  have h := simple (v j) (ι j) (t ≫ π j ▷ Y)
  rwa [pair, pre_product_left, pre_comp] at h

/-- Associativity turns the final two factors into one test. -/
theorem controlled_pair {a : OperatorFamily W X} {b : OperatorFamily W Y}
    {c : OperatorFamily W Z} (good : χ.Controlled pos B a)
    (hb : b ∈ S.space _) (hc : c ∈ S.space _) (test : χ.Admissible pos B (b.product c))
    (t : (U) ⟶ (X ⊗ Y) ⊗ Z) : χ.pair (a.product b) c t ∈ B := by
  rw [pair, product_assoc, pre_comp]
  exact good _ (S.product hb hc) test _

/-- If products of the finite rows are controlled, so are all products
of controlled operators. -/
theorem controlled_product
    (base : ∀ (i : SimpleClass C) (r : S.space i.rep), r ∈ (T i).rows →
      ∀ (j : SimpleClass C) (s : S.space j.rep), s ∈ (T j).rows → χ.Controlled pos B (r.val.product s.val))
    {a : OperatorFamily W X} {b : OperatorFamily W Y}
    (hb : b ∈ S.space _)
    (ga : χ.Controlled pos B a) (gb : χ.Controlled pos B b) :
    χ.Controlled pos B (a.product b) := by
  intro Z c hc test t
  refine χ.controlled_pair pos B ga hb hc ?_ t
  intro i r hr u
  have move (D : C) (x : OperatorFamily W D) (hx : x ∈ S.space _) (s) :
      χ.pair r.val (x.product c) s =
        χ.pair (x.product r.val) c (s ≫ (α_ _ _ _).inv ≫ (β_ _ _).hom ▷ _) := by
    rw [pair, pair, ← pre_comp, ← pre_comp, ← pre_product_left, ← S.comm r.property hx,
      product_assoc, pre_comp, pre_comp]
    simp
  rw [move _ b hb]
  refine χ.controlled_pair pos B gb r.property hc ?_ _
  intro j s hs w
  rw [pair, ← show ((s.val.product r.val).product c).pre ((α_ _ _ _).inv) =
    s.val.product (r.val.product c) by rw [product_assoc, pre_comp]; simp, pre_comp]
  exact base j s hs i r hr c hc test _

end CatLib.OperatorSystem.CharacterOver

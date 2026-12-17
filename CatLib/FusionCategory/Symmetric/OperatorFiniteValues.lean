/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:44:17 +08:00
-/
module

public import CatLib.FusionCategory.Symmetric.OperatorControl
public import CatLib.CategoryTheory.Monoidal.OperatorWords
public import CatLib.CategoryTheory.Monoidal.OperatorResidue

/-! # Finite generation of the values of a contraction character

The parameter spaces in the tests are finite dimensional. Enlarge a
finite set of scalars until it covers all the generators, all products
of test rows and the evaluation against the unit. Induction now works
over this single finitely generated subalgebra for words of any length.
-/

@[expose] public section
noncomputable section
namespace CatLib.OperatorSystem.CharacterOver
open CategoryTheory MonoidalCategory OperatorFamily FusionCenter Filter
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

local notation "B" s => Algebra.adjoin k (↑s : Set K)

private theorem eventually_scalar (k : Type*) [Field k] [Algebra k K] (x : K) :
    ∀ᶠ s : Finset K in atTop, x ∈ Algebra.adjoin k (↑s : Set K) := by
  filter_upwards [eventually_ge_atTop ({x} : Finset K)] with s h
  exact Algebra.subset_adjoin (h (Finset.mem_singleton_self _))

private theorem eventually_range {V : Type*} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (f : V →ₗ[k] K) :
    ∀ᶠ s : Finset K in atTop, ∀ v, f v ∈ B s := by
  let b := Module.finBasis k V
  have all : ∀ᶠ s : Finset K in atTop, ∀ i, f (b i) ∈ B s :=
    eventually_all.mpr (fun i => eventually_scalar k _)
  filter_upwards [all] with s h v
  rw [← b.sum_repr v, map_sum]
  exact Subalgebra.sum_mem _ fun i _ => by rw [map_smul]; exact (B s).smul_mem (h i) _

variable {C : Type*} [Category* C] [FusionCategory k C] [SymmetricCategory C]
  {W : ℕ → C} {S : OperatorSystem k W} (χ : S.CharacterOver K)
  {X Y : C} [IsAlgClosed k] [CharZero k]
  (pos : ∀ i : SimpleClass C, ∃ d : ℕ, symmetricDimension k i.rep = d)

local notation "U" => 𝟙_ C
local notation "T" i => χ.tests pos i

theorem eventually_admissible (b : OperatorFamily W Y) :
    ∀ᶠ s : Finset K in atTop, χ.Admissible pos (B s) b := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  unfold Admissible
  refine eventually_all.mpr fun i => (T i).rows.eventually_all.mpr fun r _ => ?_
  exact eventually_range (k := k) (K := K)
    (⟨⟨fun t => χ.pair r.val b t, by intros; simp [pair, pre_add]⟩,
      by intros; simp [pair, pre_smul]⟩ : ((U) ⟶ i.rep ⊗ Y) →ₗ[k] K)

theorem eventually_controlled {a : OperatorFamily W X} (ha : a ∈ S.space X) :
    ∀ᶠ s : Finset K in atTop, χ.Controlled pos (B s) a := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  have cf : ∀ᶠ s : Finset K in atTop, ∀ i, ∀ z ∈ (T i).coeff, z ∈ B s :=
    eventually_all.mpr fun i => (T i).coeff.eventually_all.mpr fun z _ => eventually_scalar k z
  have col : ∀ᶠ s : Finset K in atTop, ∀ (i : SimpleClass C) (c : S.space (i.repᘁ : C)),
      c ∈ (T i).cols → ∀ f : i.rep ⟶ X, χ.pair (a.pre f) c.val (η_ i.rep (i.repᘁ)) ∈ B s := by
    refine eventually_all.mpr fun i => (T i).cols.eventually_all.mpr fun c _ => ?_
    exact eventually_range (k := k) (K := K)
      (⟨⟨fun f => χ.pair (a.pre f) c.val (η_ i.rep (i.repᘁ)),
        by intros; simp [pair, pre_add, add_product, add_pre]⟩,
        by intros; simp [pair, pre_smul, smul_product, smul_pre]⟩ : (i.rep ⟶ X) →ₗ[k] K)
  filter_upwards [cf,col] with s e h
  exact χ.controlled_of_columns pos _ e ha h

theorem eventually_products :
    ∀ᶠ s : Finset K in atTop, ∀ (i : SimpleClass C) (r : S.space i.rep), r ∈ (T i).rows →
      ∀ (j : SimpleClass C) (q : S.space j.rep), q ∈ (T j).rows →
        χ.Controlled pos (B s) (r.val.product q.val) := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  exact eventually_all.mpr fun i => (T i).rows.eventually_all.mpr fun r _ =>
    eventually_all.mpr fun j => (T j).rows.eventually_all.mpr fun q _ =>
      χ.eventually_controlled pos (S.product r.property q.property)

variable {a : OperatorFamily W X} {b : OperatorFamily W Y}

include pos in
/-- A common finite set of scalars works on the entire word space. -/
theorem finite_values (p : CommutingPair a b) (χ : (p.system k).CharacterOver K) :
    ∃ t : Set K, t.Finite ∧ ∀ x ∈ (p.system k).space (U), χ.eval x ∈ Algebra.adjoin k t := by
  let S := p.system k
  have ha : a ∈ S.space X := word_mem_self a b k .left
  have hb : b ∈ S.space Y := word_mem_self a b k .right
  obtain ⟨s,base,adm,one,left,right⟩ := ((χ.eventually_products pos).and
    ((χ.eventually_admissible pos (unit W)).and ((χ.eventually_controlled pos S.one).and
      ((χ.eventually_controlled pos ha).and (χ.eventually_controlled pos hb))))).exists
  have all (w : Word) : χ.Controlled pos (B s) (word a b w) := by
    induction w with
    | one => exact one
    | left => exact left
    | right => exact right
    | pair u v hu hv => exact χ.controlled_product pos _ base (word_mem_self a b k v) hu hv
  refine ⟨s,s.finite_toSet,fun x hx => ?_⟩
  change x ∈ wordSpace a b k (U) at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w,f,rfl⟩ := hx
    have h := all w (unit W) S.one adm (f ≫ (ρ_ _).inv)
    simpa only [pair, product_unit_right, pre_comp, Category.assoc, Iso.inv_hom_id,
      Category.comp_id] using h
  | zero => rw [map_zero]; exact (B s).zero_mem
  | add x y _ _ hx hy => rw [map_add]; exact (B s).add_mem hx hy
  | smul r x _ hx => rw [map_smul]; exact (B s).smul_mem hx r

end CatLib.OperatorSystem.CharacterOver

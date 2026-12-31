/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 09:24:53 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.AffineOccurrences
public import CatLib.FusionCategory.Frobenius.FiniteConjugacy

/-! # Choosing curve samples that detect an arbitrary finite quotient -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Affine.Jets
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
open Polynomial
open scoped nonZeroDivisors
variable {J k Q : Type} [Field k] [Finite k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {D : MvPolynomial J k} [Group Q] {n : ℕ}
local notation "R₀" => MvPolynomial J k

structure Sample (J k : Type) [Field k] [Finite k] (p : ℕ) [Fact p.Prime] [CharP k p] where
  d : ℕ+
  x : J → Ext k p d

def sample {d : ℕ+} (x : Point D p d) : Sample J k p := ⟨d,x.val⟩

def Through (f : J → k[X]) (z : Sample J k p) : Prop :=
  ∃ B : PowerBasis k (Ext k p z.d), ∀ j, aeval B.gen (f j) = z.x j

def Spans (C : Classes D p Q) (f : J → k[X]) : Prop :=
  ∀ q : Q, ∃ (d : ℕ+) (x : Point D p d), IsConj (C.frob d x) q ∧ Through f (sample x)

variable [Finite J] [Finite Q] {C : Classes D p Q} {b : ∃ d, Nonempty (Point D p d)}
    (all : ∀ q, q ∈ (C.lists b).forward)

include all in
theorem higher (q : Q) (m : ℕ) :
    ∃ (d : ℕ+) (x : Point D p d), m < d.val ∧ IsConj (C.frob d x) q := by
  obtain ⟨a,ha,g,hg,h⟩ := all q
  let l := 1 + Nat.card Q * m
  have le : m < l := by
    have h : m ≤ Nat.card Q * m := Nat.le_mul_of_pos_left m Nat.card_pos
    unfold l; omega
  have pos : 0 < l := Nat.zero_lt_of_lt le
  obtain ⟨z,hz,c⟩ := (C.lists b).extend a ha g hg l pos
  obtain ⟨x,rfl⟩ := (C.mem (Nat.mul_pos ha pos)).mp hz
  refine ⟨⟨_,Nat.mul_pos ha pos⟩,x,le.trans_le (Nat.le_mul_of_pos_left _ ha),?_⟩
  have u : q^l = q := by unfold l; rw [pow_add,pow_one,pow_mul,pow_card_eq_one',one_pow,mul_one]
  exact u ▸ c.trans (h.pow l)

include all in
theorem extend_samples (S : Finset (Sample J k p))
    (inj : Set.InjOn Sample.d (S : Set (Sample J k p))) (T : Finset Q) :
    ∃ M : Finset (Sample J k p), S ⊆ M ∧ Set.InjOn Sample.d (M : Set (Sample J k p)) ∧
      ∀ q ∈ T, ∃ (d : ℕ+) (x : Point D p d), IsConj (C.frob d x) q ∧ sample x ∈ M := by
  induction T using Finset.induction_on with
  | empty => exact ⟨S,Finset.Subset.refl _,inj,by simp⟩
  | @insert q T _ ih =>
    obtain ⟨M,s,u,t⟩ := ih
    obtain ⟨d,x,hx,c⟩ := higher all q (M.sup fun z => z.d.val)
    have ne (z) (hz : z ∈ M) : z.d ≠ (sample x).d := by
      intro e
      have lt := (Finset.le_sup (f := fun z : Sample J k p => z.d.val) hz).trans_lt hx
      exact lt.ne (congrArg PNat.val e)
    refine ⟨insert (sample x) M,s.trans (Finset.subset_insert _ _),?_,?_⟩
    · intro a ha b hb e
      rcases Finset.mem_insert.mp ha with rfl|h
      · rcases Finset.mem_insert.mp hb with rfl|k
        · rfl
        exact (ne b k e.symm).elim
      rcases Finset.mem_insert.mp hb with rfl|k
      · exact (ne a h e).elim
      exact u h k e
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl|m
    · exact ⟨_,x,c,Finset.mem_insert_self _ _⟩
    obtain ⟨a,y,h,m⟩ := t r m
    exact ⟨a,y,h,Finset.mem_insert_of_mem m⟩

omit [Finite J] [Finite Q] in
theorem Spans.good {f : J → k[X]} (h : Spans C f) : MvPolynomial.aeval f D ≠ 0 := by
  obtain ⟨d,x,_,B,ev⟩ := h 1
  intro e
  have h := pullback_value B.gen ev D
  rw [e,map_zero] at h
  exact x.property h.symm

def Pattern (p n : ℕ) (m : J → ℕ) (f : J → k[X]) : Prop :=
  ∀ j, ∃ u, f j = u^(p^n) + X^(p^(m j))

omit [Finite J] in
theorem pattern_interpolation (M : Finset (Sample J k p)) (ne : M.Nonempty)
    (inj : Set.InjOn Sample.d (M : Set (Sample J k p))) (m : J → ℕ) (n : ℕ) :
    ∃ f : J → k[X], Pattern p n m f ∧ ∀ z ∈ M, Through f z := by
  have : Nonempty M := ne.to_subtype
  let F (i : M) := Ext k p i.val.d
  let B (i : M) := Field.powerBasisOfFiniteOfSeparable k (F i)
  have dimB (i : M) : (B i).dim = i.val.d.val := dim (B i)
  have unique : Injective fun i => (B i).dim := fun a b e =>
    Subtype.ext (inj a.property b.property (Subtype.ext ((dimB a).symm.trans (e.trans (dimB b)))))
  have sol (j) (i : M) : ∃ x : F i, x^(p^n) + (B i).gen^(p^(m j)) = i.val.x j := by
    have : CharP (F i) p := charP_of_injective_algebraMap (algebraMap k _).injective p
    obtain ⟨a,e⟩ := (iterateFrobeniusEquiv (F i) p n).surjective
      (i.val.x j - (B i).gen^(p^(m j)))
    exact ⟨a,eq_sub_iff_add_eq.mp e⟩
  choose y hy using sol
  choose g _ hg using fun j => interpolate B unique (y j)
  refine ⟨fun j => (g j)^(p^n) + X^(p^(m j)),fun j => ⟨_,rfl⟩,fun z hz => ⟨B ⟨z,hz⟩,fun j => ?_⟩⟩
  rw [map_add,map_pow,map_pow,aeval_X,hg]
  exact hy j ⟨z,hz⟩

include all in
theorem supply (S : Finset (Sample J k p)) (ne : S.Nonempty)
    (inj : Set.InjOn Sample.d (S : Set (Sample J k p))) (m : J → ℕ) (n : ℕ) :
    ∃ f : J → k[X], Pattern p n m f ∧ Spans C f ∧ ∀ z ∈ S, Through f z := by
  let := Fintype.ofFinite Q
  obtain ⟨M,sub,h,t⟩ := extend_samples all S inj Finset.univ
  obtain ⟨f,hf,e⟩ := pattern_interpolation M (ne.mono sub) h m n
  refine ⟨f,hf,fun q => ?_,fun z hz => e z (sub hz)⟩
  obtain ⟨d,x,c,u⟩ := t q (Finset.mem_univ _)
  exact ⟨d,x,c,e _ u⟩

theorem geometric_sample (p : ℕ) [Fact p.Prime] [CharP k p] (x : J → AlgebraicClosure k) :
    ∃ z : Sample J k p, ∀ f : J → k[X], Through f z →
      ∃ c : AlgebraicClosure k, ∀ j, aeval c (f j) = x j := by
  let F := IntermediateField.adjoin k (Set.range x)
  have : FiniteDimensional k F := IntermediateField.finiteDimensional_adjoin
    fun a _ => Algebra.IsIntegral.isIntegral a
  let d : ℕ+ := ⟨Module.finrank k F,Module.finrank_pos⟩
  let e : F ≃ₐ[k] Ext k p d := FiniteField.algEquivExtension k p d.val F rfl
  let y (j) : F := ⟨x j,IntermediateField.subset_adjoin _ _ ⟨j,rfl⟩⟩
  refine ⟨⟨d,fun j => e (y j)⟩,fun f h => ?_⟩
  obtain ⟨B,ev⟩ := h
  let i := F.val.comp e.symm.toAlgHom
  refine ⟨i B.gen,fun j => ?_⟩
  rw [aeval_algHom_apply,ev]
  change F.val (e.symm (e (y j))) = _
  rw [AlgEquiv.symm_apply_apply]
  rfl

end CatLib.Frobenius.External.Companion.Affine.Jets

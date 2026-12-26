/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from quantum-topology, Lemmas.DeligneProduct.Generation.
-/
module
public import CatLib.CategoryTheory.Abelian.DeligneProduct.Generation
public import CatLib.TensorCategory.Pivotal.DoubleCentralizer.Properties
public import CatLib.TensorCategory.HomTensor.Properties

@[expose] public section
/-! # A non-degenerate subcategory and its centralizer generate the category -/

open CategoryTheory MonoidalCategory CategoryTheory.Semisimple

universe v u

namespace ModularData

variable {I k : Type*} [Field k] [Fintype I] [DecidableEq I]

/-- Let `S` be a matrix whose rows with index in `K` satisfy
`S x y * S x z = d x * ∑ w, N y z w * S x w` for `y` in `K`, let `∑ x ∈ K, d x * S x w` vanish
for every `w` outside `L`, and let the block of `S` on `K` be invertible.  If `S one z ≠ 0` for
an index `one` in `K`, then `N y z w ≠ 0` for some `y` in `K` and some `w` in `L`. -/
theorem exists_mem_fusion_ne_zero_of_isUnit_det (S : Matrix I I k) (d : I → k)
    (N : I → I → I → k) (K : Finset I) (L : I → Prop) (one : I) (hone : one ∈ K)
    (hS : ∀ x ∈ K, ∀ y ∈ K, ∀ z, S x y * S x z = d x * ∑ w, N y z w * S x w)
    (hL : ∀ w, ¬ L w → ∑ x ∈ K, d x * S x w = 0)
    (hdet : IsUnit (Matrix.of fun i j : K => S i j).det) (z : I) (hz : S one z ≠ 0) :
    ∃ y ∈ K, ∃ w, L w ∧ N y z w ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hv : Matrix.vecMul (fun x : K => S x z) (Matrix.of fun i j : K => S i j) = 0 := by
    funext y
    simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Pi.zero_apply]
    calc ∑ x : K, S x z * S x y = ∑ x : K, d x * ∑ w, N y z w * S x w :=
          Finset.sum_congr rfl fun x _ => by rw [mul_comm, hS x x.2 y y.2 z]
      _ = ∑ w, N y z w * ∑ x : K, d x * S x w := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun x _ => by ring
      _ = 0 := Finset.sum_eq_zero fun w _ => by
          by_cases hw : L w
          · rw [hcon y y.2 w hw, zero_mul]
          · rw [Finset.sum_coe_sort K fun x => d x * S x w, hL w hw, mul_zero]
  have h0 := Matrix.eq_zero_of_vecMul_eq_zero hdet.ne_zero hv
  exact hz (congrFun h0 ⟨one, hone⟩)

end ModularData

namespace Pivotal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  {k : Type*} [Field k] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] {I : Type*} (X X' : I → C) (tr : ∀ A : C, (A ⟶ A) →ₗ[k] k)
  [∀ i, ExactPairing (X i) (X' i)] [∀ i, ExactPairing (X' i) (X i)]

section cyclic

variable [Fintype I] [DecidableEq I]

/-- **A non-degenerate subcategory and its centralizer generate the category.**  Let `K` be a
finite set of indices containing the unit, closed under duals and under the decomposition of
tensor products, whose matrix of traces of double braidings is invertible.  Then every member
of the family is isomorphic to `X y ⊗ X w` for some `y` in `K` and some `w` whose member
centralizes all members with index in `K`. -/
theorem exists_iso_tensor_of_isUnit_det
    (hcyc : ∀ (A B : C) (f : A ⟶ B) (g : B ⟶ A), tr A (f ≫ g) = tr B (g ≫ f))
    (hptr : ∀ (i : I) (V : C) (h : V ⊗ X i ⟶ V ⊗ X i),
      tr (V ⊗ X i) h = tr V (rightPartialTrace (X i) (X' i) h))
    (hunit : ∀ g : 𝟙_ C ⟶ 𝟙_ C, g = tr (𝟙_ C) g • 𝟙 (𝟙_ C))
    (hleft : ∀ i, leftTrace (X i) (X' i) (𝟙 (X i)) = tr (X i) (𝟙 (X i)) • 𝟙 (𝟙_ C))
    (o : HomOrthogonal X) (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i))
    (hX : ∀ i, 𝟙 (X i) ≠ 0) (hdec : ∀ y z, Nonempty (Decomposition X (X y ⊗ X z)))
    (one : I) (e1 : X one ≅ 𝟙_ C) (dual : I → I) (hdual : ∀ i, Nonempty (X' i ≅ X (dual i)))
    (K : Finset I) (hone : one ∈ K) (hKdual : ∀ i ∈ K, dual i ∈ K)
    (hKdec : ∀ y ∈ K, ∀ z ∈ K, ∃ D : Decomposition X (X y ⊗ X z), ∀ j, D.idx j ∈ K)
    (hKdet : IsUnit (Matrix.of fun i j : K => tr (X i ⊗ X j) (CatLib.doubleBraiding (X i) (X j)).hom).det)
    (z : I) :
    ∃ y ∈ K, ∃ w, (∀ i ∈ K, (CatLib.doubleBraiding (X w) (X i)).hom = 𝟙 (X w ⊗ X i)) ∧
      Nonempty (X z ≅ X y ⊗ X w) := by
  classical
  have h1 : 𝟙 (𝟙_ C) ≠ 0 := by
    intro h
    apply hX one
    rw [← e1.hom_inv_id, ← Category.comp_id e1.hom, h]
    simp
  have hd1 : tr (X one) (𝟙 (X one)) = 1 := by
    rw [trace_id_of_iso tr hcyc e1]
    exact trace_unit_id tr hunit h1
  let K' : Finset I := Finset.univ.filter fun w => ∀ i ∈ K, (CatLib.doubleBraiding (X w) (X i)).hom = 𝟙 (X w ⊗ X i)
  have hK' : ∀ w, w ∈ K' ↔ ∀ i ∈ K, (CatLib.doubleBraiding (X w) (X i)).hom = 𝟙 (X w ⊗ X i) := fun w => by
    simp [K']
  have h213 := sum_trace_mul_trace_monodromy X X' tr hcyc hptr hunit hleft o hs hX one e1 dual
    hdual K K' hone hKdual hKdec hK'
  have hdz : tr (X z) (𝟙 (X z)) ≠ 0 :=
    trace_id_ne_zero X X' tr hleft o hs hX one e1 dual hdual z (hdec (dual z) z).some
  -- the label level: a constituent `X w` of `X y ⊗ X z` with `y` in `K` centralizes `K`
  obtain ⟨y, hy, w, hw, hN⟩ := ModularData.exists_mem_fusion_ne_zero_of_isUnit_det
    (Matrix.of fun i j => tr (X i ⊗ X j) (CatLib.doubleBraiding (X i) (X j)).hom)
    (fun i => tr (X i) (𝟙 (X i)))
    (fun y z w => (Module.finrank k (X w ⟶ X y ⊗ X z) : k)) K (fun w => w ∈ K') one hone
    (fun x _ y _ z => trace_monodromy_mul_eq_sum X X' tr hcyc hptr o hs hX x y z (hdec y z).some)
    (fun w hw => by
      have h := h213 w
      rw [ite_eq_right hw] at h
      rw [← h]
      exact Finset.sum_congr rfl fun x _ => by
        simp only [Matrix.of_apply]
        rw [trace_monodromy_symm tr hcyc])
    hKdet z (by
      simp only [Matrix.of_apply]
      rw [trace_monodromy_symm tr hcyc, trace_monodromy_of_monodromy_eq_id tr (X one) (X' one)
        hcyc (hptr one) hunit (X z) (monodromy_one_eq_id X one e1 (X z)).2, hd1, mul_one]
      exact hdz)
  rw [hK'] at hw
  obtain ⟨f, hf⟩ : ∃ f : X w ⟶ X y ⊗ X z, f ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have : Subsingleton (X w ⟶ X y ⊗ X z) := ⟨fun p q => by rw [hcon p, hcon q]⟩
    exact hN (by rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero])
  exact ⟨dual y, hKdual y hy, w, hw, exists_iso_tensor_of_ne_zero X X' o hs hX hdec one e1 dual
    hdual K hKdual hKdec ((isUnit_det_trace_monodromy_finset_iff X X' tr hcyc hptr hunit hleft o
      hs hX one e1 dual hdual K hone hKdual hKdec).mp hKdet).2 y hy w hw z f hf⟩

end cyclic

end Pivotal

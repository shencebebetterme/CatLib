/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from quantum-topology, Lemmas.Pivotal.DoubleCentralizer.
-/
module
public import CatLib.CategoryTheory.Monoidal.Centralizer.Properties
/-
The double centralizer theorem for a family of simple objects with two-sided duals and a cyclic
trace.
-/
public import CatLib.Modular.Data.DoubleCentralizer
public import CatLib.TensorCategory.Pivotal.DoubleCentralizer
import all CatLib.TensorCategory.Pivotal.DoubleCentralizer

@[expose] public section
/-! # The double centralizer theorem for a family of simple objects -/

open CategoryTheory MonoidalCategory CategoryTheory.Semisimple

universe v u

namespace Pivotal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  {k : Type*} [Field k] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] {I : Type*} (X X' : I → C) (tr : ∀ A : C, (A ⟶ A) →ₗ[k] k)
  [∀ i, ExactPairing (X i) (X' i)] [∀ i, ExactPairing (X' i) (X i)]

omit [Preadditive C] [BraidedCategory C] [∀ i, ExactPairing (X' i) (X i)] in
/-- The dual of the unit member of a Hom-orthogonal family of nonzero objects is the unit
member. -/
theorem dualIndex_one [Preadditive C] (o : HomOrthogonal X) (hX : ∀ i, 𝟙 (X i) ≠ 0) (one : I)
    (e1 : X one ≅ 𝟙_ C) (dual : I → I) (hdual : ∀ i, Nonempty (X' i ≅ X (dual i))) :
    dual one = one := by
  obtain ⟨e⟩ := hdual one
  let p : ExactPairing (𝟙_ C) (X' one) := exactPairingCongrLeft e1.symm
  exact eq_of_iso o hX ⟨e.symm ≪≫ rightDualIso p exactPairingUnit ≪≫ e1.symm⟩

omit [BraidedCategory C] in
/-- The trace of the identity of a member of the family is nonzero, when the left dimension of
each member is given by the trace. -/
theorem trace_id_ne_zero
    (hleft : ∀ i, leftTrace (X i) (X' i) (𝟙 (X i)) = tr (X i) (𝟙 (X i)) • 𝟙 (𝟙_ C))
    (o : HomOrthogonal X) (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i))
    (hX : ∀ i, 𝟙 (X i) ≠ 0) (one : I) (e1 : X one ≅ 𝟙_ C) (dual : I → I)
    (hdual : ∀ i, Nonempty (X' i ≅ X (dual i))) (i : I)
    (D : Decomposition X (X (dual i) ⊗ X i)) : tr (X i) (𝟙 (X i)) ≠ 0 :=
  dim_ne_zero_of_decomposition X X' (fun i => tr (X i) (𝟙 (X i))) hleft o hs hX ⟨one, ⟨e1⟩⟩ i
    ⟨decompositionCongr D (whiskerRightIso (hdual i).some (X i)).symm⟩

/-- The killing identity for a subcategory: let `K` be a finite set of indices containing the
unit, closed under duals, and such that the tensor product of two members with index in `K` is a
finite direct sum of members with index in `K`.  Then the sum of the loops around `V` coloured by
the members with index in `K`, weighted by their dimensions, absorbs the double braiding of `V`
with `X u` for `u` in `K`. -/
theorem sum_encircle_whiskerRight_comp_monodromy_of_finset
    (hleft : ∀ i, leftTrace (X i) (X' i) (𝟙 (X i)) = tr (X i) (𝟙 (X i)) • 𝟙 (𝟙_ C))
    (o : HomOrthogonal X) (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i))
    (hX : ∀ i, 𝟙 (X i) ≠ 0) (one : I) (e1 : X one ≅ 𝟙_ C) (dual : I → I)
    (hdual : ∀ i, Nonempty (X' i ≅ X (dual i)))
    (K : Finset I) (hone : one ∈ K) (hKdual : ∀ i ∈ K, dual i ∈ K)
    (hKdec : ∀ y ∈ K, ∀ z ∈ K, ∃ D : Decomposition X (X y ⊗ X z), ∀ j, D.idx j ∈ K)
    (V : C) (u : I) (hu : u ∈ K) :
    (∑ i ∈ K, tr (X i) (𝟙 (X i)) • encircle (X i) (X' i) V) ▷ X u ≫ (CatLib.doubleBraiding V (X u)).hom =
      (∑ i ∈ K, tr (X i) (𝟙 (X i)) • encircle (X i) (X' i) V) ▷ X u :=
  sum_smul_encircle_whiskerRight_comp_monodromy_of_finset X X' (fun i => tr (X i) (𝟙 (X i)))
    hleft o hs hX one e1 dual hdual K hone hKdual hKdec V u hu

omit [MonoidalPreadditive C] [MonoidalLinear k C] [∀ i, ExactPairing (X i) (X' i)]
  [∀ i, ExactPairing (X' i) (X i)] in
/-- The sum over `K` of the traces of the double braidings of `V` with the members, weighted by
the dimensions, is the trace of the weighted sum of the loops around `V`. -/
theorem sum_trace_mul_trace_monodromy_eq_trace_sum_encircle
    [∀ i, ExactPairing (X i) (X' i)] [∀ i, ExactPairing (X' i) (X i)]
    (hptr : ∀ (i : I) (V : C) (h : V ⊗ X i ⟶ V ⊗ X i),
      tr (V ⊗ X i) h = tr V (rightPartialTrace (X i) (X' i) h))
    (K : Finset I) (V : C) :
    ∑ i ∈ K, tr (X i) (𝟙 (X i)) * tr (V ⊗ X i) (CatLib.doubleBraiding V (X i)).hom =
      tr V (∑ i ∈ K, tr (X i) (𝟙 (X i)) • encircle (X i) (X' i) V) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, hptr]
  rfl

/-- **Müger's Lemma 2.13 for a family of simple objects.**  Let `K` be a finite set of indices
containing the unit, closed under duals and under the decomposition of tensor products, and let
`K'` be its centralizer: the set of the indices `w` such that the double braiding of `X w` with
`X i` is trivial for all `i` in `K`.  Then `∑ i ∈ K, d i * s w i` is `d w * ∑ i ∈ K, d i ^ 2`
if `w` lies in `K'`, and `0` otherwise, where `d i` is the trace of the identity of `X i` and
`s w i` the trace of the double braiding of `X w` and `X i`. -/
theorem sum_trace_mul_trace_monodromy [DecidableEq I]
    (hcyc : ∀ (A B : C) (f : A ⟶ B) (g : B ⟶ A), tr A (f ≫ g) = tr B (g ≫ f))
    (hptr : ∀ (i : I) (V : C) (h : V ⊗ X i ⟶ V ⊗ X i),
      tr (V ⊗ X i) h = tr V (rightPartialTrace (X i) (X' i) h))
    (hunit : ∀ g : 𝟙_ C ⟶ 𝟙_ C, g = tr (𝟙_ C) g • 𝟙 (𝟙_ C))
    (hleft : ∀ i, leftTrace (X i) (X' i) (𝟙 (X i)) = tr (X i) (𝟙 (X i)) • 𝟙 (𝟙_ C))
    (o : HomOrthogonal X) (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i))
    (hX : ∀ i, 𝟙 (X i) ≠ 0) (one : I) (e1 : X one ≅ 𝟙_ C) (dual : I → I)
    (hdual : ∀ i, Nonempty (X' i ≅ X (dual i)))
    (K K' : Finset I) (hone : one ∈ K) (hKdual : ∀ i ∈ K, dual i ∈ K)
    (hKdec : ∀ y ∈ K, ∀ z ∈ K, ∃ D : Decomposition X (X y ⊗ X z), ∀ j, D.idx j ∈ K)
    (hK' : ∀ w, w ∈ K' ↔ ∀ i ∈ K, (CatLib.doubleBraiding (X w) (X i)).hom = 𝟙 (X w ⊗ X i)) (w : I) :
    ∑ i ∈ K, tr (X i) (𝟙 (X i)) * tr (X w ⊗ X i) (CatLib.doubleBraiding (X w) (X i)).hom =
      if w ∈ K' then tr (X w) (𝟙 (X w)) * ∑ i ∈ K, tr (X i) (𝟙 (X i)) ^ 2 else 0 := by
  split_ifs with hw
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [trace_monodromy_of_monodromy_eq_id tr (X i) (X' i) hcyc (hptr i) hunit (X w)
      ((hK' w).mp hw i hi)]
    ring
  · rw [hK' w] at hw
    obtain ⟨u, hu⟩ := not_forall.mp hw
    obtain ⟨huK, hu⟩ := Classical.not_imp.mp hu
    rw [sum_trace_mul_trace_monodromy_eq_trace_sum_encircle X X' tr hptr K (X w)]
    obtain ⟨κ, hκ⟩ := hs w (∑ i ∈ K, tr (X i) (𝟙 (X i)) • encircle (X i) (X' i) (X w))
    have hkill := sum_encircle_whiskerRight_comp_monodromy_of_finset X X' tr hleft o hs hX one e1
      dual hdual K hone hKdual hKdec (X w) u huK
    rw [hκ] at hkill
    have hκ0 : κ = 0 := by
      by_contra hne
      apply hu
      have h2 : κ • (CatLib.doubleBraiding (X w) (X u)).hom = κ • 𝟙 (X w ⊗ X u) := by
        simpa using hkill
      exact smul_right_injective _ hne h2
    rw [hκ, hκ0, zero_smul, map_zero]

section modular

variable [Fintype I] [DecidableEq I]

/-- **Modularity criterion for a subcategory.**  Let `K` be a finite set of indices containing
the unit, closed under duals and under the decomposition of tensor products.  The matrix of
traces of double braidings of the members with index in `K` is invertible if and only if the sum
of the squares of their dimensions is nonzero and the unit is the only index in `K` whose member
centralizes all members with index in `K`. -/
theorem isUnit_det_trace_monodromy_finset_iff
    (hcyc : ∀ (A B : C) (f : A ⟶ B) (g : B ⟶ A), tr A (f ≫ g) = tr B (g ≫ f))
    (hptr : ∀ (i : I) (V : C) (h : V ⊗ X i ⟶ V ⊗ X i),
      tr (V ⊗ X i) h = tr V (rightPartialTrace (X i) (X' i) h))
    (hunit : ∀ g : 𝟙_ C ⟶ 𝟙_ C, g = tr (𝟙_ C) g • 𝟙 (𝟙_ C))
    (hleft : ∀ i, leftTrace (X i) (X' i) (𝟙 (X i)) = tr (X i) (𝟙 (X i)) • 𝟙 (𝟙_ C))
    (o : HomOrthogonal X) (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i))
    (hX : ∀ i, 𝟙 (X i) ≠ 0) (one : I) (e1 : X one ≅ 𝟙_ C) (dual : I → I)
    (hdual : ∀ i, Nonempty (X' i ≅ X (dual i)))
    (K : Finset I) (hone : one ∈ K) (hKdual : ∀ i ∈ K, dual i ∈ K)
    (hKdec : ∀ y ∈ K, ∀ z ∈ K, ∃ D : Decomposition X (X y ⊗ X z), ∀ j, D.idx j ∈ K) :
    IsUnit (Matrix.of fun i j : K => tr (X i ⊗ X j) (CatLib.doubleBraiding (X i) (X j)).hom).det ↔
      ∑ i ∈ K, tr (X i) (𝟙 (X i)) ^ 2 ≠ 0 ∧
        ∀ w ∈ K, (∀ u ∈ K, (CatLib.doubleBraiding (X w) (X u)).hom = 𝟙 (X w ⊗ X u)) → w = one := by
  classical
  have h1 : 𝟙 (𝟙_ C) ≠ 0 := by
    intro h
    apply hX one
    rw [← e1.hom_inv_id, ← Category.comp_id e1.hom, h]
    simp
  have hd1 : tr (X one) (𝟙 (X one)) = 1 := by
    rw [trace_id_of_iso tr hcyc e1]
    exact trace_unit_id tr hunit h1
  have hinv := dualIndex_involutive o hX dual hdual
  let K' : Finset I := Finset.univ.filter fun w => ∀ i ∈ K, (CatLib.doubleBraiding (X w) (X i)).hom = 𝟙 (X w ⊗ X i)
  have hK' : ∀ w, w ∈ K' ↔ ∀ i ∈ K, (CatLib.doubleBraiding (X w) (X i)).hom = 𝟙 (X w ⊗ X i) := fun w => by
    simp [K']
  have key := ModularData.isUnit_det_iff_sum_dim_sq_ne_zero_and_transparent_eq_one
    (N := fun y z w : K => Module.finrank k (X w ⟶ X y ⊗ X z))
    (dual := fun i : K => (⟨dual i, hKdual i i.2⟩ : K)) (one := (⟨one, hone⟩ : K))
    (S := Matrix.of fun i j : K => tr (X i ⊗ X j) (CatLib.doubleBraiding (X i) (X j)).hom)
    (d := fun i : K => tr (X i) (𝟙 (X i)))
    (fun w : K => ∀ u ∈ K, (CatLib.doubleBraiding (X w) (X u)).hom = 𝟙 (X w ⊗ X u))
    (fun i => Subtype.ext (hinv i))
    (fun y z => by
      have h := finrank_unit_hom_tensor_family o hs hX dual hdual (y : I) (z : I)
      rw [← (Linear.homCongr k e1 (Iso.refl (X (y : I) ⊗ X (z : I)))).finrank_eq] at h
      rw [h]
      exact if_congr ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩ rfl rfl)
    (fun x y z => by
      obtain ⟨D, hD⟩ := hKdec y y.2 z z.2
      exact trace_monodromy_mul_eq_sum (fun i : K => X i) (fun i : K => X' i) tr hcyc
        (fun i => hptr i) (fun i j hij => o fun h => hij (Subtype.ext h)) (fun i => hs i)
        (fun i => hX i) x y z (decompositionRestrict D K hD))
    (fun x y => trace_monodromy_symm tr hcyc _ _)
    (fun x => ?_) hd1 (fun w hw x => ?_) (fun w hw => ?_)
  · rw [key]
    refine and_congr (by rw [Finset.sum_coe_sort K fun i => tr (X i) (𝟙 (X i)) ^ 2]) ?_
    exact ⟨fun h w hw hu => congrArg Subtype.val (h ⟨w, hw⟩ hu),
      fun h w hu => Subtype.ext (h w w.2 hu)⟩
  · simp only [Matrix.of_apply]
    rw [trace_monodromy_of_monodromy_eq_id tr (X one) (X' one) hcyc (hptr one) hunit (X x)
      (monodromy_one_eq_id X one e1 (X x)).2, hd1, mul_one]
  · simp only [Matrix.of_apply]
    exact trace_monodromy_of_monodromy_eq_id tr (X w) (X' w) hcyc (hptr w) hunit (X x)
      (CatLib.Centralizes.symm (hw x x.2))
  · have h := sum_trace_mul_trace_monodromy X X' tr hcyc hptr hunit hleft o hs hX one e1 dual
      hdual K K' hone hKdual hKdec hK' w
    rw [ite_eq_right (fun hw' => hw ((hK' w).mp hw'))] at h
    simp only [Matrix.of_apply]
    rw [Finset.sum_coe_sort K fun x =>
      tr (X x) (𝟙 (X x)) * tr (X x ⊗ X w) (CatLib.doubleBraiding (X x) (X w)).hom, ← h]
    exact Finset.sum_congr rfl fun x _ => by rw [trace_monodromy_symm tr hcyc]

/-- In a family whose matrix of traces of double braidings is invertible, the sum of the squares
of the dimensions is nonzero, the unit is the only member that centralizes all members, and the
square of the matrix is the sum of the squares of the dimensions times the permutation matrix of
the duality. -/
theorem modular_family
    (hcyc : ∀ (A B : C) (f : A ⟶ B) (g : B ⟶ A), tr A (f ≫ g) = tr B (g ≫ f))
    (hptr : ∀ (i : I) (V : C) (h : V ⊗ X i ⟶ V ⊗ X i),
      tr (V ⊗ X i) h = tr V (rightPartialTrace (X i) (X' i) h))
    (hunit : ∀ g : 𝟙_ C ⟶ 𝟙_ C, g = tr (𝟙_ C) g • 𝟙 (𝟙_ C))
    (hleft : ∀ i, leftTrace (X i) (X' i) (𝟙 (X i)) = tr (X i) (𝟙 (X i)) • 𝟙 (𝟙_ C))
    (o : HomOrthogonal X) (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i))
    (hX : ∀ i, 𝟙 (X i) ≠ 0) (hdec : ∀ y z, Nonempty (Decomposition X (X y ⊗ X z)))
    (one : I) (e1 : X one ≅ 𝟙_ C) (dual : I → I) (hdual : ∀ i, Nonempty (X' i ≅ X (dual i)))
    (hdet : IsUnit (Matrix.of fun i j => tr (X i ⊗ X j) (CatLib.doubleBraiding (X i) (X j)).hom).det) :
    ∑ i, tr (X i) (𝟙 (X i)) ^ 2 ≠ 0 ∧
      (∀ w, (∀ i, (CatLib.doubleBraiding (X w) (X i)).hom = 𝟙 (X w ⊗ X i)) → w = one) ∧
      ∀ y z, ((Matrix.of fun i j => tr (X i ⊗ X j) (CatLib.doubleBraiding (X i) (X j)).hom) *
        (Matrix.of fun i j => tr (X i ⊗ X j) (CatLib.doubleBraiding (X i) (X j)).hom)) y z =
          if z = dual y then ∑ i, tr (X i) (𝟙 (X i)) ^ 2 else 0 := by
  classical
  have h1 : 𝟙 (𝟙_ C) ≠ 0 := by
    intro h
    apply hX one
    rw [← e1.hom_inv_id, ← Category.comp_id e1.hom, h]
    simp
  have hd1 : tr (X one) (𝟙 (X one)) = 1 := by
    rw [trace_id_of_iso tr hcyc e1]
    exact trace_unit_id tr hunit h1
  have hinv := dualIndex_involutive o hX dual hdual
  let T : Finset I := Finset.univ.filter fun w => ∀ i, (CatLib.doubleBraiding (X w) (X i)).hom = 𝟙 (X w ⊗ X i)
  have hT : ∀ w, w ∈ T ↔ ∀ i ∈ Finset.univ, (CatLib.doubleBraiding (X w) (X i)).hom = 𝟙 (X w ⊗ X i) := fun w => by
    simp [T]
  have hT' : ∀ w, w ∈ T ↔ ∀ i, (CatLib.doubleBraiding (X w) (X i)).hom = 𝟙 (X w ⊗ X i) := fun w => by
    simp [T]
  have h213 := sum_trace_mul_trace_monodromy X X' tr hcyc hptr hunit hleft o hs hX one e1 dual
    hdual Finset.univ T (Finset.mem_univ _) (fun i _ => Finset.mem_univ _)
    (fun y _ z _ => ⟨(hdec y z).some, fun j => Finset.mem_univ _⟩) hT
  have hN1 : ∀ y z, Module.finrank k (X one ⟶ X y ⊗ X z) = if z = dual y then 1 else 0 :=
    fun y z => by
      rw [← finrank_unit_hom_tensor_family o hs hX dual hdual y z]
      exact (Linear.homCongr k e1 (Iso.refl (X y ⊗ X z))).finrank_eq
  have hS : ∀ x y z, tr (X x ⊗ X y) (CatLib.doubleBraiding (X x) (X y)).hom *
      tr (X x ⊗ X z) (CatLib.doubleBraiding (X x) (X z)).hom =
      tr (X x) (𝟙 (X x)) * ∑ w, (Module.finrank k (X w ⟶ X y ⊗ X z) : k) *
        tr (X x ⊗ X w) (CatLib.doubleBraiding (X x) (X w)).hom := fun x y z =>
    trace_monodromy_mul_eq_sum X X' tr hcyc hptr o hs hX x y z (hdec y z).some
  have hsum : ∀ w, ∑ x, tr (X x) (𝟙 (X x)) * tr (X x ⊗ X w) (CatLib.doubleBraiding (X x) (X w)).hom =
      if w ∈ T then tr (X w) (𝟙 (X w)) * ∑ i, tr (X i) (𝟙 (X i)) ^ 2 else 0 := fun w => by
    rw [← h213 w]
    exact Finset.sum_congr rfl fun x _ => by rw [trace_monodromy_symm tr hcyc]
  have key := (ModularData.isUnit_det_iff_sum_dim_sq_ne_zero_and_transparent_eq_one
    (N := fun y z w => Module.finrank k (X w ⟶ X y ⊗ X z)) (dual := dual) (one := one)
    (S := Matrix.of fun i j => tr (X i ⊗ X j) (CatLib.doubleBraiding (X i) (X j)).hom)
    (d := fun i => tr (X i) (𝟙 (X i))) (fun w => w ∈ T) hinv hN1 hS
    (fun x y => trace_monodromy_symm tr hcyc _ _)
    (fun x => by
      simp only [Matrix.of_apply]
      rw [trace_monodromy_of_monodromy_eq_id tr (X one) (X' one) hcyc (hptr one) hunit (X x)
        (monodromy_one_eq_id X one e1 (X x)).2, hd1, mul_one])
    hd1
    (fun w hw x => by
      simp only [Matrix.of_apply]
      exact trace_monodromy_of_monodromy_eq_id tr (X w) (X' w) hcyc (hptr w) hunit (X x)
        (CatLib.Centralizes.symm ((hT' w).mp hw x)))
    (fun w hw => by
      simp only [Matrix.of_apply]
      rw [hsum w, ite_eq_right hw])).mp hdet
  refine ⟨key.1, fun w hw => key.2 w ((hT' w).mpr hw), ?_⟩
  refine ModularData.S_mul_S_apply_of_sum_dim_mul_S (N := fun y z w =>
    Module.finrank k (X w ⟶ X y ⊗ X z)) (d := fun i => tr (X i) (𝟙 (X i))) hN1 hS
    (fun x y => trace_monodromy_symm tr hcyc _ _) fun w => ?_
  simp only [Matrix.of_apply]
  rw [hsum w]
  by_cases hw : w = one
  · subst hw
    rw [ite_eq_left ((hT' w).mpr fun i => (monodromy_one_eq_id X w e1 (X i)).1), ite_eq_left rfl, hd1,
      one_mul]
  · rw [ite_eq_right fun h => hw (key.2 w h), ite_eq_right hw]

/-- **The double centralizer theorem for a family of simple objects** (Müger, *On the structure
of modular categories*, Theorem 3.2).  Let the matrix of traces of double braidings of the family
be invertible.  Let `K` be a set of indices containing the unit, closed under duals and under the
decomposition of tensor products, let `K'` be its centralizer and `K''` the centralizer of `K'`.
Then `K'' = K`, and the product of the sums of the squares of the dimensions over `K` and over
`K'` is the sum over the whole family. -/
theorem centralizer_centralizer_eq
    (hcyc : ∀ (A B : C) (f : A ⟶ B) (g : B ⟶ A), tr A (f ≫ g) = tr B (g ≫ f))
    (hptr : ∀ (i : I) (V : C) (h : V ⊗ X i ⟶ V ⊗ X i),
      tr (V ⊗ X i) h = tr V (rightPartialTrace (X i) (X' i) h))
    (hunit : ∀ g : 𝟙_ C ⟶ 𝟙_ C, g = tr (𝟙_ C) g • 𝟙 (𝟙_ C))
    (hleft : ∀ i, leftTrace (X i) (X' i) (𝟙 (X i)) = tr (X i) (𝟙 (X i)) • 𝟙 (𝟙_ C))
    (o : HomOrthogonal X) (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i))
    (hX : ∀ i, 𝟙 (X i) ≠ 0) (hdec : ∀ y z, Nonempty (Decomposition X (X y ⊗ X z)))
    (one : I) (e1 : X one ≅ 𝟙_ C) (dual : I → I) (hdual : ∀ i, Nonempty (X' i ≅ X (dual i)))
    (hdet : IsUnit (Matrix.of fun i j => tr (X i ⊗ X j) (CatLib.doubleBraiding (X i) (X j)).hom).det)
    (K K' K'' : Finset I) (hone : one ∈ K) (hKdual : ∀ i ∈ K, dual i ∈ K)
    (hKdec : ∀ y ∈ K, ∀ z ∈ K, ∃ D : Decomposition X (X y ⊗ X z), ∀ j, D.idx j ∈ K)
    (hK' : ∀ w, w ∈ K' ↔ ∀ i ∈ K, (CatLib.doubleBraiding (X w) (X i)).hom = 𝟙 (X w ⊗ X i))
    (hK'' : ∀ w, w ∈ K'' ↔ ∀ i ∈ K', (CatLib.doubleBraiding (X w) (X i)).hom = 𝟙 (X w ⊗ X i)) :
    K'' = K ∧ (∑ i ∈ K, tr (X i) (𝟙 (X i)) ^ 2) * ∑ i ∈ K', tr (X i) (𝟙 (X i)) ^ 2 =
      ∑ i, tr (X i) (𝟙 (X i)) ^ 2 := by
  obtain ⟨hD, -, hSS⟩ := modular_family X X' tr hcyc hptr hunit hleft o hs hX hdec one e1 dual
    hdual hdet
  have hinv := dualIndex_involutive o hX dual hdual
  have hdone := dualIndex_one X X' o hX one e1 dual hdual
  have hd : ∀ i, tr (X i) (𝟙 (X i)) ≠ 0 := fun i =>
    trace_id_ne_zero X X' tr hleft o hs hX one e1 dual hdual i (hdec (dual i) i).some
  have hone' : one ∈ K' := (hK' one).mpr fun i _ => (monodromy_one_eq_id X one e1 (X i)).1
  have hK'dual : ∀ i ∈ K', dual i ∈ K' := fun w hw =>
    (hK' (dual w)).mpr (dual_mem_of_forall_monodromy_eq_id X X' dual hdual K w ((hK' w).mp hw))
  have hK'dec : ∀ y ∈ K', ∀ z ∈ K', ∃ D : Decomposition X (X y ⊗ X z), ∀ j, D.idx j ∈ K' :=
    fun y hy z hz => ⟨(hdec y z).some, fun j => (hK' _).mpr
      (idx_mem_of_forall_monodromy_eq_id X K y z ((hK' y).mp hy) ((hK' z).mp hz) _ j)⟩
  have h1 := sum_trace_mul_trace_monodromy X X' tr hcyc hptr hunit hleft o hs hX one e1 dual
    hdual K K' hone hKdual hKdec hK'
  have h2 := sum_trace_mul_trace_monodromy X X' tr hcyc hptr hunit hleft o hs hX one e1 dual
    hdual K' K'' hone' hK'dual hK'dec hK''
  exact ⟨ModularData.double_centralizer_eq (one := one)
      (S := Matrix.of fun i j => tr (X i ⊗ X j) (CatLib.doubleBraiding (X i) (X j)).hom)
      (d := fun i => tr (X i) (𝟙 (X i))) hinv hSS hd hKdual h1 h2 hdone hD hone,
    ModularData.sum_dim_sq_mul_sum_dim_sq (one := one)
      (S := Matrix.of fun i j => tr (X i ⊗ X j) (CatLib.doubleBraiding (X i) (X j)).hom)
      (d := fun i => tr (X i) (𝟙 (X i))) hinv hSS hKdual h1 h2 hdone (hd one) hD hone⟩

/-- **The centralizer of a modular subcategory of a modular category is modular** (Müger,
Corollary 3.5), for a family of simple objects.  Let the matrix of traces of double braidings of
the family be invertible, let `K` be a set of indices containing the unit, closed under duals and
under the decomposition of tensor products, and let `K'` be its centralizer.  If the matrix of
traces of double braidings of the members with index in `K` is invertible, then so is that of the
members with index in `K'`. -/
theorem isUnit_det_trace_monodromy_centralizer
    (hcyc : ∀ (A B : C) (f : A ⟶ B) (g : B ⟶ A), tr A (f ≫ g) = tr B (g ≫ f))
    (hptr : ∀ (i : I) (V : C) (h : V ⊗ X i ⟶ V ⊗ X i),
      tr (V ⊗ X i) h = tr V (rightPartialTrace (X i) (X' i) h))
    (hunit : ∀ g : 𝟙_ C ⟶ 𝟙_ C, g = tr (𝟙_ C) g • 𝟙 (𝟙_ C))
    (hleft : ∀ i, leftTrace (X i) (X' i) (𝟙 (X i)) = tr (X i) (𝟙 (X i)) • 𝟙 (𝟙_ C))
    (o : HomOrthogonal X) (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i))
    (hX : ∀ i, 𝟙 (X i) ≠ 0) (hdec : ∀ y z, Nonempty (Decomposition X (X y ⊗ X z)))
    (one : I) (e1 : X one ≅ 𝟙_ C) (dual : I → I) (hdual : ∀ i, Nonempty (X' i ≅ X (dual i)))
    (hdet : IsUnit (Matrix.of fun i j => tr (X i ⊗ X j) (CatLib.doubleBraiding (X i) (X j)).hom).det)
    (K K' : Finset I) (hone : one ∈ K) (hKdual : ∀ i ∈ K, dual i ∈ K)
    (hKdec : ∀ y ∈ K, ∀ z ∈ K, ∃ D : Decomposition X (X y ⊗ X z), ∀ j, D.idx j ∈ K)
    (hK' : ∀ w, w ∈ K' ↔ ∀ i ∈ K, (CatLib.doubleBraiding (X w) (X i)).hom = 𝟙 (X w ⊗ X i))
    (hKdet : IsUnit (Matrix.of fun i j : K => tr (X i ⊗ X j) (CatLib.doubleBraiding (X i) (X j)).hom).det) :
    IsUnit (Matrix.of fun i j : K' => tr (X i ⊗ X j) (CatLib.doubleBraiding (X i) (X j)).hom).det := by
  classical
  let K'' : Finset I :=
    Finset.univ.filter fun w => ∀ i ∈ K', (CatLib.doubleBraiding (X w) (X i)).hom = 𝟙 (X w ⊗ X i)
  have hK'' : ∀ w, w ∈ K'' ↔ ∀ i ∈ K', (CatLib.doubleBraiding (X w) (X i)).hom = 𝟙 (X w ⊗ X i) := fun w => by
    simp [K'']
  obtain ⟨hKK, hprod⟩ := centralizer_centralizer_eq X X' tr hcyc hptr hunit hleft o hs hX hdec
    one e1 dual hdual hdet K K' K'' hone hKdual hKdec hK' hK''
  obtain ⟨hD, -, -⟩ := modular_family X X' tr hcyc hptr hunit hleft o hs hX hdec one e1 dual
    hdual hdet
  have hone' : one ∈ K' := (hK' one).mpr fun i _ => (monodromy_one_eq_id X one e1 (X i)).1
  have hK'dual : ∀ i ∈ K', dual i ∈ K' := fun w hw =>
    (hK' (dual w)).mpr (dual_mem_of_forall_monodromy_eq_id X X' dual hdual K w ((hK' w).mp hw))
  have hK'dec : ∀ y ∈ K', ∀ z ∈ K', ∃ D : Decomposition X (X y ⊗ X z), ∀ j, D.idx j ∈ K' :=
    fun y hy z hz => ⟨(hdec y z).some, fun j => (hK' _).mpr
      (idx_mem_of_forall_monodromy_eq_id X K y z ((hK' y).mp hy) ((hK' z).mp hz) _ j)⟩
  have hZ := ((isUnit_det_trace_monodromy_finset_iff X X' tr hcyc hptr hunit hleft o hs hX one
    e1 dual hdual K hone hKdual hKdec).mp hKdet).2
  refine (isUnit_det_trace_monodromy_finset_iff X X' tr hcyc hptr hunit hleft o hs hX one e1
    dual hdual K' hone' hK'dual hK'dec).mpr ⟨fun h0 => hD ?_, fun w hw hw' => ?_⟩
  · rw [← hprod, h0, mul_zero]
  · have hwK : w ∈ K := by
      rw [← hKK]
      exact (hK'' w).mpr hw'
    exact hZ w hwK ((hK' w).mp hw)

end modular

end Pivotal

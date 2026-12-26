/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.Abelian.DeligneProduct.TensorHom
public import CatLib.TensorCategory.Pivotal.DoubleCentralizer
public import CatLib.TensorCategory.Pivotal.NormalizedLoop
public import CatLib.TensorCategory.HomTensor

@[expose] public section
/-! # A non-degenerate subcategory and its centralizer generate the category -/

open CategoryTheory MonoidalCategory CategoryTheory.Semisimple

universe v u

namespace CategoryTheory

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- If the tensor product of morphisms maps `(A ⟶ A) ⊗ (B ⟶ B)` onto the endomorphisms of
`A ⊗ B`, and the endomorphisms of `A` and of `B` are scalars, then so are those of `A ⊗ B`. -/
theorem exists_eq_smul_id_tensor_of_surjective {A B : C}
    (hsurj : Function.Surjective (tensorHomLinear k A A B B))
    (hA : ∀ f : A ⟶ A, ∃ c : k, f = c • 𝟙 A) (hB : ∀ f : B ⟶ B, ∃ c : k, f = c • 𝟙 B)
    (f : A ⊗ B ⟶ A ⊗ B) : ∃ c : k, f = c • 𝟙 (A ⊗ B) := by
  obtain ⟨t, rfl⟩ := hsurj f
  induction t using TensorProduct.inductionOn with
  | tmul a b =>
    obtain ⟨c, rfl⟩ := hA a
    obtain ⟨c', rfl⟩ := hB b
    refine ⟨c * c', ?_⟩
    rw [tensorHomLinear_tmul, tensorHom_def, MonoidalLinear.smul_whiskerRight,
      MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, smul_smul,
      id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.comp_id]
  | add s t hs ht =>
    obtain ⟨c, hc⟩ := hs
    obtain ⟨c', hc'⟩ := ht
    exact ⟨c + c', by rw [map_add, hc, hc', add_smul]⟩

end CategoryTheory

namespace Pivotal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  {k : Type*} [Field k] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] {I : Type*} (X X' : I → C) (tr : ∀ A : C, (A ⟶ A) →ₗ[k] k)
  [∀ i, ExactPairing (X i) (X' i)] [∀ i, ExactPairing (X' i) (X i)]

section core

omit [∀ i, ExactPairing (X' i) (X i)] in
/-- **The tensor product of morphisms is bijective on a subcategory with trivial centre and its
centralizer.**  Let `K` be a set of indices closed under duals and under the decomposition of
tensor products, such that the unit is the only index in `K` whose member centralizes all
members with index in `K`.  For `a`, `b` in `K` and `w`, `w'` whose members centralize all
members with index in `K`, the tensor product of morphisms is a bijection from
`(X a ⟶ X b) ⊗ (X w ⟶ X w')` onto the morphisms `X a ⊗ X w ⟶ X b ⊗ X w'`. -/
theorem tensorHomLinear_bijective_of_forall_eq_one
    (o : HomOrthogonal X) (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i))
    (hX : ∀ i, 𝟙 (X i) ≠ 0) (hdec : ∀ y z, Nonempty (Decomposition X (X y ⊗ X z)))
    (one : I) (e1 : X one ≅ 𝟙_ C) (dual : I → I) (hdual : ∀ i, Nonempty (X' i ≅ X (dual i)))
    (K : Finset I) (hKdual : ∀ i ∈ K, dual i ∈ K)
    (hKdec : ∀ y ∈ K, ∀ z ∈ K, ∃ D : Decomposition X (X y ⊗ X z), ∀ j, D.idx j ∈ K)
    (hZ : ∀ w ∈ K, (∀ u ∈ K, (CatLib.doubleBraiding (X w) (X u)).hom = 𝟙 (X w ⊗ X u)) → w = one)
    (a b : I) (ha : a ∈ K) (hb : b ∈ K) (w w' : I)
    (hw : ∀ i ∈ K, (CatLib.doubleBraiding (X w) (X i)).hom = 𝟙 (X w ⊗ X i))
    (hw' : ∀ i ∈ K, (CatLib.doubleBraiding (X w') (X i)).hom = 𝟙 (X w' ⊗ X i)) :
    Function.Bijective (tensorHomLinear k (X a) (X b) (X w) (X w')) := by
  let _ : ExactPairing (X b) (X (dual b)) := exactPairingCongrRight (hdual b).some.symm
  let _ : ExactPairing (X w) (X (dual w)) := exactPairingCongrRight (hdual w).some.symm
  obtain ⟨DA, hDA⟩ := hKdec (dual b) (hKdual b hb) a ha
  obtain ⟨DB⟩ := hdec w' (dual w)
  refine tensorHomLinear_bijective_of_decomposition (X a) (X b) (X w) (X w') (X (dual b))
    (X (dual w)) o hs hX e1 DA DB fun j j' hjj => hZ _ (hDA j) ?_
  rw [hjj]
  exact idx_mem_of_forall_monodromy_eq_id X K w' (dual w) hw'
    (dual_mem_of_forall_monodromy_eq_id X X' dual hdual K w hw) DB j'

omit [∀ i, ExactPairing (X' i) (X i)] in
/-- Let `K` be a set of indices closed under duals and under the decomposition of tensor
products, such that the unit is the only index in `K` whose member centralizes all members with
index in `K`.  If `y` lies in `K`, the member `X w` centralizes all members with index in `K`,
and there is a nonzero morphism `X w ⟶ X y ⊗ X z`, then `X z` is isomorphic to
`X (dual y) ⊗ X w`. -/
theorem exists_iso_tensor_of_ne_zero
    (o : HomOrthogonal X) (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i))
    (hX : ∀ i, 𝟙 (X i) ≠ 0) (hdec : ∀ y z, Nonempty (Decomposition X (X y ⊗ X z)))
    (one : I) (e1 : X one ≅ 𝟙_ C) (dual : I → I) (hdual : ∀ i, Nonempty (X' i ≅ X (dual i)))
    (K : Finset I) (hKdual : ∀ i ∈ K, dual i ∈ K)
    (hKdec : ∀ y ∈ K, ∀ z ∈ K, ∃ D : Decomposition X (X y ⊗ X z), ∀ j, D.idx j ∈ K)
    (hZ : ∀ w ∈ K, (∀ u ∈ K, (CatLib.doubleBraiding (X w) (X u)).hom = 𝟙 (X w ⊗ X u)) → w = one)
    (y : I) (hy : y ∈ K) (w : I) (hw : ∀ i ∈ K, (CatLib.doubleBraiding (X w) (X i)).hom = 𝟙 (X w ⊗ X i))
    (z : I) (f : X w ⟶ X y ⊗ X z) (hf : f ≠ 0) : Nonempty (X z ≅ X (dual y) ⊗ X w) := by
  -- bend `f` to a nonzero morphism `X (dual y) ⊗ X w ⟶ X z`
  let _ : ExactPairing (X y) (X (dual y)) := exactPairingCongrRight (hdual y).some.symm
  let g : X (dual y) ⊗ X w ⟶ X z := (tensorLeftHomEquiv (X w) (X y) (X (dual y)) (X z)).symm f
  have hg : g ≠ 0 := by
    intro h0
    apply hf
    have h := (tensorLeftHomEquiv (X w) (X y) (X (dual y)) (X z)).apply_symm_apply f
    rw [show (tensorLeftHomEquiv (X w) (X y) (X (dual y)) (X z)).symm f = 0 from h0] at h
    rw [← h]
    simp [tensorLeftHomEquiv]
  -- the source of this morphism has scalar endomorphisms, hence is a member of the family
  have hsc : ∀ p : X (dual y) ⊗ X w ⟶ X (dual y) ⊗ X w, ∃ c : k, p = c • 𝟙 _ :=
    exists_eq_smul_id_tensor_of_surjective (tensorHomLinear_bijective_of_forall_eq_one X X' o hs
      hX hdec one e1 dual hdual K hKdual hKdec hZ (dual y) (dual y) (hKdual y hy) (hKdual y hy)
      w w hw hw).2 (hs _) (hs _)
  have hne : 𝟙 (X (dual y) ⊗ X w) ≠ 0 := by
    intro h0
    apply hg
    rw [← Category.id_comp g, h0, Limits.zero_comp]
  obtain ⟨j, ⟨e⟩⟩ := (hdec (dual y) w).some.exists_iso_of_scalarEnd hsc hne hX
  have hjz : j = z := by
    by_contra hne'
    apply hg
    rw [← Category.id_comp g, ← e.hom_inv_id, Category.assoc, o.eq_zero hne' (e.inv ≫ g),
      Limits.comp_zero]
  subst hjz
  exact ⟨e.symm⟩

omit [∀ i, ExactPairing (X' i) (X i)] in
/-- In the situation of `tensorHomLinear_bijective_of_forall_eq_one`, the tensor product of a
member with index in `K` and a member centralizing `K` is not a zero object. -/
theorem id_tensor_ne_zero_of_forall_eq_one
    (o : HomOrthogonal X) (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i))
    (hX : ∀ i, 𝟙 (X i) ≠ 0) (hdec : ∀ y z, Nonempty (Decomposition X (X y ⊗ X z)))
    (one : I) (e1 : X one ≅ 𝟙_ C) (dual : I → I) (hdual : ∀ i, Nonempty (X' i ≅ X (dual i)))
    (K : Finset I) (hKdual : ∀ i ∈ K, dual i ∈ K)
    (hKdec : ∀ y ∈ K, ∀ z ∈ K, ∃ D : Decomposition X (X y ⊗ X z), ∀ j, D.idx j ∈ K)
    (hZ : ∀ w ∈ K, (∀ u ∈ K, (CatLib.doubleBraiding (X w) (X u)).hom = 𝟙 (X w ⊗ X u)) → w = one)
    (y : I) (hy : y ∈ K) (w : I) (hw : ∀ i ∈ K, (CatLib.doubleBraiding (X w) (X i)).hom = 𝟙 (X w ⊗ X i)) :
    𝟙 (X y ⊗ X w) ≠ 0 := by
  intro h0
  have hinj := (tensorHomLinear_bijective_of_forall_eq_one X X' o hs hX hdec one e1 dual hdual K
    hKdual hKdec hZ y y hy hy w w hw hw).1
  have h : tensorHomLinear k (X y) (X y) (X w) (X w) (𝟙 (X y) ⊗ₜ[k] 𝟙 (X w)) =
      tensorHomLinear k (X y) (X y) (X w) (X w) 0 := by
    rw [tensorHomLinear_tmul, id_tensorHom_id, h0, map_zero]
  exact CatLib.TensorCategory.tmul_ne_zero_of_ne_zero (hX y) (hX w) (hinj h)

omit [∀ i, ExactPairing (X' i) (X i)] in
/-- **The tensor product of a simple object of a subcategory with trivial centre and a simple
object of its centralizer is simple.**  In the situation of
`tensorHomLinear_bijective_of_forall_eq_one`, for `y` in `K` and `w` centralizing `K` the
object `X y ⊗ X w` is isomorphic to a member of the family. -/
theorem exists_iso_tensor_of_forall_eq_one
    (o : HomOrthogonal X) (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i))
    (hX : ∀ i, 𝟙 (X i) ≠ 0) (hdec : ∀ y z, Nonempty (Decomposition X (X y ⊗ X z)))
    (one : I) (e1 : X one ≅ 𝟙_ C) (dual : I → I) (hdual : ∀ i, Nonempty (X' i ≅ X (dual i)))
    (K : Finset I) (hKdual : ∀ i ∈ K, dual i ∈ K)
    (hKdec : ∀ y ∈ K, ∀ z ∈ K, ∃ D : Decomposition X (X y ⊗ X z), ∀ j, D.idx j ∈ K)
    (hZ : ∀ w ∈ K, (∀ u ∈ K, (CatLib.doubleBraiding (X w) (X u)).hom = 𝟙 (X w ⊗ X u)) → w = one)
    (y : I) (hy : y ∈ K) (w : I) (hw : ∀ i ∈ K, (CatLib.doubleBraiding (X w) (X i)).hom = 𝟙 (X w ⊗ X i)) :
    ∃ z, Nonempty (X z ≅ X y ⊗ X w) := by
  obtain ⟨z, ⟨e⟩⟩ := (hdec y w).some.exists_iso_of_scalarEnd
    (exists_eq_smul_id_tensor_of_surjective (tensorHomLinear_bijective_of_forall_eq_one X X' o hs
      hX hdec one e1 dual hdual K hKdual hKdec hZ y y hy hy w w hw hw).2 (hs _) (hs _))
    (id_tensor_ne_zero_of_forall_eq_one X X' o hs hX hdec one e1 dual hdual K hKdual hKdec hZ y
      hy w hw) hX
  exact ⟨z, ⟨e.symm⟩⟩

omit [∀ i, ExactPairing (X' i) (X i)] in
/-- In the situation of `tensorHomLinear_bijective_of_forall_eq_one`, the factors of a tensor
product `X y ⊗ X w` with `y` in `K` and `w` centralizing `K` are determined by its isomorphism
class. -/
theorem eq_and_eq_of_iso_tensor_of_forall_eq_one
    (o : HomOrthogonal X) (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i))
    (hX : ∀ i, 𝟙 (X i) ≠ 0) (hdec : ∀ y z, Nonempty (Decomposition X (X y ⊗ X z)))
    (one : I) (e1 : X one ≅ 𝟙_ C) (dual : I → I) (hdual : ∀ i, Nonempty (X' i ≅ X (dual i)))
    (K : Finset I) (hKdual : ∀ i ∈ K, dual i ∈ K)
    (hKdec : ∀ y ∈ K, ∀ z ∈ K, ∃ D : Decomposition X (X y ⊗ X z), ∀ j, D.idx j ∈ K)
    (hZ : ∀ w ∈ K, (∀ u ∈ K, (CatLib.doubleBraiding (X w) (X u)).hom = 𝟙 (X w ⊗ X u)) → w = one)
    (y y' : I) (hy : y ∈ K) (hy' : y' ∈ K) (w w' : I)
    (hw : ∀ i ∈ K, (CatLib.doubleBraiding (X w) (X i)).hom = 𝟙 (X w ⊗ X i))
    (hw' : ∀ i ∈ K, (CatLib.doubleBraiding (X w') (X i)).hom = 𝟙 (X w' ⊗ X i))
    (e : X y ⊗ X w ≅ X y' ⊗ X w') : y = y' ∧ w = w' := by
  have hsurj := (tensorHomLinear_bijective_of_forall_eq_one X X' o hs hX hdec one e1 dual hdual
    K hKdual hKdec hZ y y' hy hy' w w' hw hw').2
  have hne := id_tensor_ne_zero_of_forall_eq_one X X' o hs hX hdec one e1 dual hdual K hKdual
    hKdec hZ y hy w hw
  by_contra hcon
  apply hne
  have h0 : ∀ t, tensorHomLinear k (X y) (X y') (X w) (X w') t = 0 := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul a b =>
      rcases not_and_or.mp hcon with h | h
      · rw [o.eq_zero h a, TensorProduct.zero_tmul, map_zero]
      · rw [o.eq_zero h b, TensorProduct.tmul_zero, map_zero]
    | add s t hs ht => rw [map_add, hs, ht, add_zero]
  obtain ⟨t, ht⟩ := hsurj e.hom
  rw [← e.hom_inv_id, ← ht, h0, Limits.zero_comp]

omit [∀ i, ExactPairing (X' i) (X i)] in
/-- **The simple objects of the category are the products of those of the subcategory and of
its centralizer.**  In the situation of `tensorHomLinear_bijective_of_forall_eq_one`, let `K'`
be the set of the indices centralizing `K`, and let every member of the family be isomorphic to
some `X y ⊗ X w` with `y` in `K` and `w` in `K'`.  Then `(y, w) ↦ X y ⊗ X w` induces a
bijection from `K × K'` onto the index set. -/
theorem exists_equiv_prod_of_forall_eq_one
    (o : HomOrthogonal X) (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i))
    (hX : ∀ i, 𝟙 (X i) ≠ 0) (hdec : ∀ y z, Nonempty (Decomposition X (X y ⊗ X z)))
    (one : I) (e1 : X one ≅ 𝟙_ C) (dual : I → I) (hdual : ∀ i, Nonempty (X' i ≅ X (dual i)))
    (K : Finset I) (hKdual : ∀ i ∈ K, dual i ∈ K)
    (hKdec : ∀ y ∈ K, ∀ z ∈ K, ∃ D : Decomposition X (X y ⊗ X z), ∀ j, D.idx j ∈ K)
    (hZ : ∀ w ∈ K, (∀ u ∈ K, (CatLib.doubleBraiding (X w) (X u)).hom = 𝟙 (X w ⊗ X u)) → w = one)
    (K' : Finset I) (hK' : ∀ w, w ∈ K' ↔ ∀ i ∈ K, (CatLib.doubleBraiding (X w) (X i)).hom = 𝟙 (X w ⊗ X i))
    (hgen : ∀ z, ∃ y ∈ K, ∃ w, (∀ i ∈ K, (CatLib.doubleBraiding (X w) (X i)).hom = 𝟙 (X w ⊗ X i)) ∧
      Nonempty (X z ≅ X y ⊗ X w)) :
    ∃ e : K × K' ≃ I, ∀ p : K × K', Nonempty (X (e p) ≅ X p.1 ⊗ X p.2) := by
  choose f hf using fun p : K × K' => exists_iso_tensor_of_forall_eq_one X X' o hs hX hdec one
    e1 dual hdual K hKdual hKdec hZ p.1 p.1.2 p.2 ((hK' _).mp p.2.2)
  refine ⟨Equiv.ofBijective f ⟨fun p q hpq => ?_, fun z => ?_⟩, hf⟩
  · have h := eq_and_eq_of_iso_tensor_of_forall_eq_one X X' o hs hX hdec one e1 dual hdual K
      hKdual hKdec hZ p.1 q.1 p.1.2 q.1.2 p.2 q.2 ((hK' _).mp p.2.2) ((hK' _).mp q.2.2)
      ((hf p).some.symm ≪≫ eqToIso (congrArg X hpq) ≪≫ (hf q).some)
    exact Prod.ext (Subtype.ext h.1) (Subtype.ext h.2)
  · obtain ⟨y, hy, w, hw, ⟨e⟩⟩ := hgen z
    refine ⟨(⟨y, hy⟩, ⟨w, (hK' w).mpr hw⟩), ?_⟩
    exact eq_of_iso o hX ⟨(hf (⟨y, hy⟩, ⟨w, (hK' w).mpr hw⟩)).some ≪≫ e.symm⟩

end core

section loop

variable [DecidableEq I]

/-- **A non-degenerate subcategory and its centralizer generate the category**, for arbitrary
two-sided duals and no trace.  Let every object be a finite direct sum of members of the
family, and let `K` be a finite set of indices containing the unit, closed under duals and
under the decomposition of tensor products.  Let the loop coloured `X i` act on `X v` by the
scalar `m v i`, and let `dR i` be the right dimension of `X i`.  If the matrix of the
normalised loops `m v i / dR i` with `v`, `i` in `K` is invertible, then every member of the
family is isomorphic to `X y ⊗ X w` for some `y` in `K` and some `w` whose member centralizes
all members with index in `K`; moreover the unit is the only index in `K` whose member
centralizes all members with index in `K`. -/
theorem exists_iso_tensor_of_isUnit_det_encircle
    (o : HomOrthogonal X) (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i))
    (hX : ∀ i, 𝟙 (X i) ≠ 0) (hdec : ∀ Z : C, Nonempty (Decomposition X Z))
    (one : I) (e1 : X one ≅ 𝟙_ C) (dual : I → I) (hdual : ∀ i, Nonempty (X' i ≅ X (dual i)))
    (K : Finset I) (hone : one ∈ K) (hKdual : ∀ i ∈ K, dual i ∈ K)
    (hKdec : ∀ y ∈ K, ∀ z ∈ K, ∃ D : Decomposition X (X y ⊗ X z), ∀ j, D.idx j ∈ K)
    (m : I → I → k) (hm : ∀ v i, encircle (X i) (X' i) (X v) = m v i • 𝟙 (X v))
    (dR : I → k) (hdR : ∀ i, rightTrace (X i) (X' i) (𝟙 (X i)) = dR i • 𝟙 (𝟙_ C))
    (hKdet : IsUnit (Matrix.of fun v i : K => m v i / dR i).det) :
    (∀ w ∈ K, (∀ u ∈ K, (CatLib.doubleBraiding (X w) (X u)).hom = 𝟙 (X w ⊗ X u)) → w = one) ∧
      ∀ z, ∃ y ∈ K, ∃ w, (∀ i ∈ K, (CatLib.doubleBraiding (X w) (X i)).hom = 𝟙 (X w ⊗ X i)) ∧
        Nonempty (X z ≅ X y ⊗ X w) := by
  have h1 : 𝟙 (𝟙_ C) ≠ 0 := by
    intro h
    apply hX one
    rw [← e1.hom_inv_id, ← Category.comp_id e1.hom, h]
    simp
  have hunit' : ∀ g : 𝟙_ C ⟶ 𝟙_ C, ∃ c : k, g = c • 𝟙 (𝟙_ C) := by
    intro g
    obtain ⟨c, hc⟩ := hs one (e1.hom ≫ g ≫ e1.inv)
    refine ⟨c, ?_⟩
    calc g = e1.inv ≫ (e1.hom ≫ g ≫ e1.inv) ≫ e1.hom := by simp
      _ = c • 𝟙 (𝟙_ C) := by rw [hc]; simp
  choose dL hdL using fun i => hunit' (leftTrace (X i) (X' i) (𝟙 (X i)))
  have hdL0 : ∀ i, dL i ≠ 0 := fun i =>
    dim_ne_zero_of_decomposition X X' dL hdL o hs hX ⟨one, ⟨e1⟩⟩ i (hdec _)
  have hdR0 : ∀ i, dR i ≠ 0 := fun i hi =>
    rightTrace_id_ne_zero o hs hX e1 (X i) (X' i) (hs i) (hX i) (hdec _).some
      (by rw [hdR i, hi, zero_smul])
  -- a loop around a strand that centralizes its colour is the right dimension of the colour
  have hm1 : ∀ v i, (CatLib.doubleBraiding (X v) (X i)).hom = 𝟙 (X v ⊗ X i) → m v i = dR i := by
    intro v i h
    have h2 := hm v i
    rw [encircle, h, rightPartialTrace_id, hdR i] at h2
    have h3 : (dR i - m v i) • 𝟙 (X v) = 0 := by
      rw [sub_smul, ← h2]
      simp
    rcases smul_eq_zero.mp h3 with h4 | h4
    · exact (sub_eq_zero.mp h4).symm
    · exact absurd h4 (hX v)
  have hZ : ∀ w ∈ K, (∀ u ∈ K, (CatLib.doubleBraiding (X w) (X u)).hom = 𝟙 (X w ⊗ X u)) → w = one := by
    intro w hw hwc
    by_contra hne
    have hrow : (Matrix.of fun v i : K => m v i / dR i) ⟨w, hw⟩ =
        (Matrix.of fun v i : K => m v i / dR i) ⟨one, hone⟩ := by
      funext i
      simp only [Matrix.of_apply]
      rw [hm1 w i (hwc i i.2), hm1 one i (monodromy_one_eq_id X one e1 (X i)).1]
    exact hKdet.ne_zero (Matrix.det_zero_of_row_eq (fun h => hne (congrArg Subtype.val h)) hrow)
  refine ⟨hZ, fun z => ?_⟩
  by_contra hcon
  push Not at hcon
  -- no summand of `X y ⊗ X z` with `y` in `K` centralizes `K`
  have hnot : ∀ y ∈ K, ∀ (D : Decomposition X (X y ⊗ X z)) (j : Fin D.n),
      ¬ ∀ i ∈ K, (CatLib.doubleBraiding (X (D.idx j)) (X i)).hom = 𝟙 (X (D.idx j) ⊗ X i) := by
    intro y hy D j hc
    have hι : D.ι j ≠ 0 := by
      intro h0
      apply hX (D.idx j)
      rw [← D.ι_π j, h0, Limits.zero_comp]
    obtain ⟨e⟩ := exists_iso_tensor_of_ne_zero X X' o hs hX (fun y z => hdec _) one e1 dual
      hdual K hKdual hKdec hZ y hy (D.idx j) hc z (D.ι j) hι
    exact (hcon (dual y) (hKdual y hy) (D.idx j) hc).false e
  -- the weighted sum of the loops coloured by `K` vanishes on such a summand
  have hvan : ∀ w, (¬ ∀ i ∈ K, (CatLib.doubleBraiding (X w) (X i)).hom = 𝟙 (X w ⊗ X i)) →
      ∑ i ∈ K, dL i * m w i = 0 := by
    intro w hw
    obtain ⟨u, hu⟩ := not_forall.mp hw
    obtain ⟨huK, hu⟩ := Classical.not_imp.mp hu
    have hkill := sum_smul_encircle_whiskerRight_comp_monodromy_of_finset X X' dL hdL o hs hX
      one e1 dual hdual K hone hKdual hKdec (X w) u huK
    have hsum : ∑ i ∈ K, dL i • encircle (X i) (X' i) (X w) =
        (∑ i ∈ K, dL i * m w i) • 𝟙 (X w) := by
      rw [Finset.sum_smul]
      exact Finset.sum_congr rfl fun i _ => by rw [hm, smul_smul]
    rw [hsum] at hkill
    by_contra hne
    apply hu
    have h2 : (∑ i ∈ K, dL i * m w i) • (CatLib.doubleBraiding (X w) (X u)).hom =
        (∑ i ∈ K, dL i * m w i) • 𝟙 (X w ⊗ X u) := by
      simpa using hkill
    exact smul_right_injective _ hne h2
  -- hence the vector `dL i * m z i` is annihilated by the matrix of `K`
  have hv : Matrix.mulVec (Matrix.of fun v i : K => m v i / dR i)
      (fun i : K => dL i * m z i) = 0 := by
    funext y
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
    obtain ⟨D⟩ := hdec (X y ⊗ X z)
    exact sum_normalized_encircle_mul_eq_zero (X y) (X' y) (X z) (X' z) (fun i : K => X i)
      (fun i : K => X' i) h1 hunit' (fun i => hs i) (fun i : K => dL i) (fun i => hdR i)
      (fun i => hdR0 i) (hdL y) (hdL0 y) (hdL z) (hdL0 z) (fun i => hm y i) (fun i => hm z i) D
      (fun i j => m (D.idx j) i) (fun i j => hm (D.idx j) i) (fun j => by
        rw [Finset.sum_coe_sort K fun i => dL i * m (D.idx j) i]
        exact hvan _ (hnot y y.2 D j))
  have h0 := congrFun (Matrix.eq_zero_of_mulVec_eq_zero hKdet.ne_zero hv) ⟨one, hone⟩
  simp only [Pi.zero_apply] at h0
  rw [hm1 z one (monodromy_one_eq_id X one e1 (X z)).2] at h0
  exact mul_ne_zero (hdL0 one) (hdR0 one) h0

end loop

end Pivotal

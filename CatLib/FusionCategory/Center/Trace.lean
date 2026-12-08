module

public import CatLib.TensorCategory.Ribbon.RibbonTrace
public import CatLib.FusionCategory.Grothendieck.FusionRing

/-! # Ribbon traces on induced objects

Section 3 of the rank-two paper uses two different descriptions of the trace of
the twist. This file computes the trace of every power of the twist on any
object of a ribbon fusion category in terms of its simple multiplicities.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CatLib

namespace CatLib.FusionCenter

/-- The balancing identity already normalizes the twist on the tensor unit. -/
theorem twist_tensorUnit {D : Type*} [Category* D] [MonoidalCategory D] [BraidedCategory D]
    (t : BraidingTwist D) : t.θ.hom.app (𝟙_ D) = 𝟙 _ := by
  let f := t.θ.hom.app (𝟙_ D)
  let u := (λ_ (𝟙_ D)).hom
  have : IsIso f := inferInstanceAs (IsIso (t.θ.hom.app _))
  have : IsIso u := inferInstanceAs (IsIso (λ_ (𝟙_ D)).hom)
  have db : (doubleBraiding (𝟙_ D) (𝟙_ D)).hom = 𝟙 _ := by
    simp [doubleBraiding, unitors_inv_equal]
  have h := t.θ.hom.naturality u
  change u ≫ f = t.θ.hom.app (𝟙_ D ⊗ 𝟙_ D) ≫ u at h
  rw [t.tensor, db, Category.id_comp, tensorHom_def, Category.assoc] at h
  change u ≫ f = (f ▷ 𝟙_ D) ≫ ((𝟙_ D) ◁ f) ≫ (λ_ _).hom at h
  rw [leftUnitor_naturality] at h
  apply (whiskerRight_iff _ _).mp
  rw [id_whiskerRight]
  apply (cancel_mono u).mp
  apply (cancel_mono f).mp
  simpa [Category.assoc] using h.symm

/-- Closing the identity ribbon of the tensor unit gives the identity scalar. -/
theorem ribbonTrace_id_unit {C : Type*} [Category* C] [MonoidalCategory C]
    [BraidedCategory C] [RigidCategory C] (r : RibbonStructure C) : r.trace (𝟙 (𝟙_ C)) = 1 := by
  apply End.ext
  rw [r.trace_eq_closure_of_pairing (exactPairingUnit (C := C))]
  rw [twist_tensorUnit r.toBraidingTwist]
  change (ρ_ (𝟙_ C)).inv ≫ (𝟙 _ ≫ 𝟙 _) ▷ (𝟙_ C) ≫
    (β_ (𝟙_ C) (𝟙_ C)).hom ≫ (ρ_ (𝟙_ C)).hom = 𝟙 _
  simp [unitors_inv_equal]

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
  [Abelian C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]
  [MonoidalPreadditive C] [IsFusionCategory k C]

attribute [local instance] Abelian.hasFiniteBiproducts

/-- The scalar-valued categorical trace uses the canonical identification of
endomorphisms of the tensor unit with the ground field. -/
def ribbonTrace (r : RibbonStructure C) (X : C) : (X ⟶ X) →ₗ[k] k :=
  (TensorCategory.unitEndEquiv (k := k) (C := C)).symm.toLinearMap.comp
    (End.linearEquiv.symm.toLinearMap.comp (r.traceLinear k X))

omit [IsAlgClosed k] in
/-- The ribbon dimension of the tensor unit is one. -/
theorem ribbonTrace_tensorUnit (r : RibbonStructure C) :
    ribbonTrace k r (𝟙_ C) (𝟙 _) = 1 := by
  exact (congrArg (TensorCategory.unitEndEquiv (k := k) (C := C)).symm (ribbonTrace_id_unit r)).trans (map_one _)

/-- Schur's lemma expresses the twist on a simple as a scalar. -/
def twistScalar (r : RibbonStructure C) (i : SimpleClass C) : k :=
  (AlgEquiv.ofBijective (Algebra.ofId k (End i.rep)) (split_of_isAlgClosed C k i.rep)).symm
    (End.of (r.θ.hom.app i.rep))

theorem twistScalar_smul_id (r : RibbonStructure C) (i : SimpleClass C) :
    twistScalar k r i • 𝟙 i.rep = r.θ.hom.app i.rep := by
  let E := AlgEquiv.ofBijective (Algebra.ofId k (End i.rep)) (split_of_isAlgClosed C k i.rep)
  have h := E.apply_symm_apply (End.of (r.θ.hom.app i.rep))
  change (algebraMap k (End i.rep)) (twistScalar k r i) = _ at h
  simpa [Algebra.algebraMap_eq_smul_one] using congrArg End.asHom h

/-- Triviality of the twist on an object forces triviality on each of its
simple constituents, detected by a nonzero multiplicity. -/
theorem twistScalar_eq_one_of_occurs (r : RibbonStructure C) (Y : C)
    (hY : r.θ.hom.app Y = 𝟙 Y) (i : SimpleClass C)
    (hi : Module.finrank k (i.rep ⟶ Y) ≠ 0) : twistScalar k r i = 1 := by
  obtain ⟨f, hf⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (Nat.pos_of_ne_zero hi)
  have h := r.θ.hom.naturality f
  change f ≫ r.θ.hom.app Y = r.θ.hom.app i.rep ≫ f at h
  rw [hY, ← twistScalar_smul_id k r i, Linear.smul_comp] at h
  apply smul_left_injective k hf
  simpa using h.symm

/-- Passing to the Schur scalar preserves finite order. -/
theorem twistScalar_isOfFinOrder (r : RibbonStructure C) (i : SimpleClass C)
    (hi : IsOfFinOrder (End.of (r.θ.hom.app i.rep))) : IsOfFinOrder (twistScalar k r i) :=
  MonoidHom.isOfFinOrder
    (AlgEquiv.ofBijective (Algebra.ofId k (End i.rep))
      (split_of_isAlgClosed C k i.rep)).symm.toMonoidHom hi

omit [IsAlgClosed k] in
private theorem trace_simple_sum (r : RibbonStructure C) (a : 𝟭 C ⟶ 𝟭 C)
    {X : C} {n : ℕ} {V : Fin n → C} (e : X ≅ ⨁ V) :
    ribbonTrace k r X (a.app X) = ∑ j, ribbonTrace k r (V j) (a.app (V j)) := by
  let inc (j : Fin n) := biproduct.ι V j ≫ e.inv
  let pr (j : Fin n) := e.hom ≫ biproduct.π V j
  have spl (j) : inc j ≫ pr j = 𝟙 _ := by simp [inc, pr]
  have total : ∑ j, pr j ≫ inc j = 𝟙 X := by
    simp only [inc, pr, Category.assoc, ← Preadditive.comp_sum]
    simp_rw [← Category.assoc (biproduct.π V _)]; rw [← Preadditive.sum_comp, biproduct.total]
    simp
  have decomp : a.app X = ∑ j, (pr j ≫ inc j) ≫ a.app X := by
    rw [← Preadditive.sum_comp, total]
    simp
  rw [decomp, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Category.assoc]
  have cyclic := r.trace_cyclic (pr j) (inc j ≫ a.app X)
  have natural := a.naturality (inc j)
  change inc j ≫ a.app X = a.app (V j) ≫ inc j at natural
  have eq : (inc j ≫ a.app X) ≫ pr j = a.app (V j) := by
    rw [natural, Category.assoc, spl]
    exact Category.comp_id _
  rw [eq] at cyclic
  exact congrArg (TensorCategory.unitEndEquiv (k := k) (C := C)).symm cyclic

variable [Fintype (SimpleClass C)]

omit [BraidedCategory C] in
/-- Regroup a sum over a simple decomposition by the isomorphism class of the
summand. The number of occurrences is the dimension of the corresponding Hom space. -/
theorem sum_simple_weights {X : C} {n : ℕ} {V : Fin n → C} [∀ j, Simple (V j)]
    (e : X ≅ ⨁ V) (w : SimpleClass C → k) :
    (∑ j, w (SimpleClass.of (V j))) = ∑ i, (Module.finrank k (i.rep ⟶ X) : k) * w i := by
  classical
  have counts (i : SimpleClass C) :
      Module.finrank k (i.rep ⟶ X) = ∑ j, if i = SimpleClass.of (V j) then 1 else 0 := by
    refine (hom_finrank_map_of_decomposition k e (𝟭 C) i.rep).trans ?_
    apply Finset.sum_congr rfl
    intro j _
    change Module.finrank k (i.rep ⟶ V j) = _
    rw [finrank_hom_simple_simple k, ← SimpleClass.of_eq_iff, SimpleClass.of_rep]
  simp_rw [counts, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Closing a natural endomorphism of the identity weights its traces on
the simple objects by the multiplicities in the input object. -/
theorem ribbonTrace_sum_simples (r : RibbonStructure C) (a : 𝟭 C ⟶ 𝟭 C) (X : C) :
    ribbonTrace k r X (a.app X) = ∑ i : SimpleClass C,
      (Module.finrank k (i.rep ⟶ X) : k) * ribbonTrace k r i.rep (a.app i.rep) := by
  obtain ⟨n, V, hV, ⟨e⟩⟩ := IsMultifusionCategory.semisimple (k := k) X
  let (j : Fin n) : Simple (V j) := hV j
  rw [trace_simple_sum k r a e, ← sum_simple_weights k e]
  apply Finset.sum_congr rfl
  intro j _
  let v := SimpleClass.repOfIso (V j)
  have hn := a.naturality v.hom
  change v.hom ≫ a.app (V j) = a.app (SimpleClass.of (V j)).rep ≫ v.hom at hn
  have conj : v.inv ≫ a.app (SimpleClass.of (V j)).rep ≫ v.hom = a.app (V j) := by
    simpa using congrArg (v.inv ≫ ·) hn.symm
  exact congrArg (TensorCategory.unitEndEquiv (k := k) (C := C)).symm
    (conj ▸ r.trace_conjugate v (a.app _))

/-- The twist trace formula, including the untwisted dimension at power zero
and the first twist moment at power one. -/
theorem ribbonTrace_twist_pow (r : RibbonStructure C) (X : C) (p : ℕ) :
    ribbonTrace k r X ((End.of (r.θ.hom.app X) ^ p).asHom) = ∑ i : SimpleClass C,
      (Module.finrank k (i.rep ⟶ X) : k) * (twistScalar k r i ^ p) *
      ribbonTrace k r i.rep (𝟙 i.rep) := by
  have components (Y : C) : ((End.of r.θ.hom ^ p).asHom).app Y =
      (End.of (r.θ.hom.app Y) ^ p).asHom := by induction p <;> simp_all [pow_succ]
  have h := ribbonTrace_sum_simples k r ((End.of r.θ.hom ^ p).asHom) X
  simp_rw [components] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro i _
  rw [← twistScalar_smul_id k r i]
  change _ * ribbonTrace k r i.rep (((twistScalar k r i • (1 : End i.rep)) ^ p).asHom) = _
  rw [smul_pow, one_pow]
  change _ * ribbonTrace k r i.rep (_ • 𝟙 i.rep) = _
  rw [map_smul, smul_eq_mul, mul_assoc]

/-- The zero-trace theorem for an induced object gives the vanishing sum over
its actual central simple constituents that enters the rank-two obstruction. -/
theorem twist_moment_of_trace_zero (r : RibbonStructure C) (X : C)
    (hx : r.trace (r.θ.hom.app X) = 0) :
    ∑ i : SimpleClass C, (Module.finrank k (i.rep ⟶ X) : k) * twistScalar k r i *
      ribbonTrace k r i.rep (𝟙 i.rep) = 0 := by
  have h := ribbonTrace_twist_pow k r X 1
  simp only [pow_one] at h
  rw [← h]
  exact (congrArg (TensorCategory.unitEndEquiv (k := k) (C := C)).symm hx).trans (map_zero _)

end CatLib.FusionCenter

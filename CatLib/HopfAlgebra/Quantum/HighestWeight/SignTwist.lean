/-
Copyright 2026 Anthropic PBC. Apache-2.0.
The sign normalization argument is adapted from quantum-topology 4934c65.
-/
module

public import CatLib.HopfAlgebra.Quantum.HighestWeight.DrinfeldJimbo
public import CatLib.HopfAlgebra.Quantum.OneDimensional
public import CatLib.HopfAlgebra.Representation.RightWinding

/-! # Sign twists of highest-weight modules -/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup

open ModuleRep.Action HopfIndicator Hopf
open scoped TensorProduct
variable {k I : Type*} [Field k] (D : Datum k I) (s : I → ↥({1, -1} : Set k))


theorem signWind_gen (a : Generator I) : rightWindHom ((characterEquiv D).symm s) (gen D a) =
    (match a with | .E i | .K i | .Kinv i => (s i : k) | .F _ => 1) • gen D a := by
  cases a <;> simp [rightWindHom, delta, E, F, K, Kinv, signValue]

theorem signWind_involutive : Function.Involutive (rightWindHom ((characterEquiv D).symm s)) := by
  have h : (rightWindHom ((characterEquiv D).symm s)).comp (rightWindHom ((characterEquiv D).symm s)) = AlgHom.id k (U D) := by
    refine QuantumGroup.hom_ext D fun a => ?_
    rw [AlgHom.comp_apply, signWind_gen, map_smul, signWind_gen, smul_smul]
    have hs (i : I) : (s i : k) * s i = 1 := by
      rcases (show (s i : k) = 1 ∨ (s i : k) = -1 from (s i).2) with e | e <;> simp [e]
    cases a <;> simp [hs]
  exact fun x => DFunLike.congr_fun h x

/-- The involutive automorphism obtained from the one-dimensional character. -/
def signTwist : U D ≃ₐ[k] U D :=
  AlgEquiv.ofAlgHom (rightWindHom ((characterEquiv D).symm s)) (rightWindHom ((characterEquiv D).symm s))
    (AlgHom.ext (signWind_involutive D s)) (AlgHom.ext (signWind_involutive D s))

@[simp] theorem signTwist_symm : (signTwist D s).symm = signTwist D s := rfl

@[simp] theorem signTwist_E (i : I) : signTwist D s (E D i) = (s i : k) • E D i :=
  signWind_gen D s (.E i)

@[simp] theorem signTwist_F (i : I) : signTwist D s (F D i) = F D i :=
  (signWind_gen D s (.F i)).trans (one_smul _ _)

@[simp] theorem signTwist_K (i : I) : signTwist D s (K D i) = (s i : k) • K D i :=
  signWind_gen D s (.K i)

variable {D} [Fintype I] (V : Type*) [AddCommGroup V] [Module k V]
  [Module (U D) V] [IsScalarTower k (U D) V] [FiniteDimensional k V]
  [IsSimpleModule (U D) V]

/-- On a primitive vector the signs of the torus eigenvalues can be
removed independently by a one-dimensional character. -/
theorem exists_signed_highest (hD : D.IsFiniteType) (hq : ¬ IsOfFinOrder D.q) :
    ∃ (v : V) (t : I → ↥({1, -1} : Set k)) (m : I → ℕ),
      v ≠ 0 ∧ (∀ i, E D i • v = 0) ∧
      ∀ i, (t i : k) • K D i • v = weight (D.param i) (m i) • v := by
  have : Nontrivial V := IsSimpleModule.nontrivial (U D) V
  let A : D.rootLattice.AlgebraOf →ₐ[k] Module.End k V :=
    (Algebra.lsmul k k V).comp (rootLatticeEquiv D).symm.toAlgHom
  have ha (a : U D) (v : V) : A (D.rootLattice.ofRoot a) v = a • v := by
    unfold A
    rw [← rootLatticeEquiv_apply, AlgHom.comp_apply,
      AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply]
    rfl
  obtain ⟨v, -, hv, hE, c, m, hK, hs⟩ :=
    Words.exists_primitive hD (D.generic_powers hq) (D.rootLattice.isRep_generators.map A).toIsPreRep
      (W := ⊤) top_ne_bot (fun _ _ _ => Submodule.mem_top) (fun _ _ _ => Submodule.mem_top)
  have h (i : I) : ∃ t : ↥({1, -1} : Set k),
      (t : k) • K D i • v = weight (D.param i) (m i) • v := by
    have hi : K D i • v = c i • v := by
      rw [← ha, LatticeDatum.ofRoot_K]
      exact hK i
    have he : c i ^ 2 = weight (D.param i) (m i) ^ 2 := by
      rw [hs, weight, Datum.param, ← Units.val_pow_eq_pow_val, ← zpow_natCast D.q (D.d i),
        ← zpow_mul, ← zpow_natCast, ← zpow_mul]
      push_cast
      rw [mul_comm (2 : ℤ)]
    rw [hi]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with eq | eq
    · exact ⟨⟨1, by simp⟩, by simp [eq]⟩
    · exact ⟨⟨-1, by simp⟩, by simp [eq]⟩
  choose t ht using h
  exact ⟨v, t, m, hv, fun i => (ha (E D i) v).symm.trans (hE i), ht⟩

/-- A suitable sign twist of any finite-dimensional simple module is type one. -/
theorem exists_typeOne_twist (hD : D.IsFiniteType) (hq : ¬ IsOfFinOrder D.q) :
    ∃ t : I → ↥({1, -1} : Set k), D.IsTypeOneModule (pullback (signTwist D t) V) := by
  classical
  obtain ⟨v, t, m, hv, hE, hK⟩ := exists_signed_highest V hD hq
  let W := pullback (signTwist D t) V
  let r := (rootLatticeEquiv D).symm
  let x := identify r W (identify (signTwist D t) V v)
  have hh : IsSimpleModule (U D) W :=
    (isSimpleModule_pullback_iff _ _).mpr ‹IsSimpleModule (U D) V›
  have := (isSimpleModule_pullback_iff r W).mpr hh
  refine ⟨t, (typeOne_iff_rootLattice D W).mpr ?_⟩
  refine LatticeDatum.isTypeOne_of_span (y := fun i => (m i : ℤ)) (v := x) ?_ ?_
    (IsSimpleModule.span_singleton_eq_top _ ?_)
  · apply mem_weightSpace_rootLattice_iff.mpr
    intro i
    rw [CartanDatum.weight_single, one_mul]
    change D.rootLattice.toral (D.rootLattice.root i) • x = _
    rw [← D.rootLattice.ofRoot_K, ← rootLatticeEquiv_apply]
    simp only [x, r, W, smul_identify, AlgEquiv.symm_apply_apply, signTwist_K, smul_assoc,
      hK, map_smul, weight, Datum.param, zpow_mul, zpow_natCast]
  · intro i
    simp only [LatticeDatum.raising, ← rootLatticeEquiv_apply, x, r, W, smul_identify,
      AlgEquiv.symm_apply_apply, signTwist_E, smul_assoc, hE, smul_zero, map_zero]
  · simpa [x] using hv

/-- The general simple module is obtained by twisting an irreducible
highest-weight module by a character. -/
theorem exists_equiv_signTwist (hD : D.IsFiniteType) (hq : ¬ IsOfFinOrder D.q) :
    ∃ (x : I → ℤ) (t : I → ↥({1, -1} : Set k)), 0 ≤ x ∧
      Nonempty (V ≃ₗ[U D] pullback (signTwist D t) (highestSimple D x)) := by
  obtain ⟨t, ht⟩ := exists_typeOne_twist V hD hq
  have := (isSimpleModule_pullback_iff (signTwist D t) V).mpr ‹IsSimpleModule (U D) V›
  have := Module.Finite.equiv (identify (signTwist D t) V)
  obtain ⟨x, ⟨hx, e⟩, -⟩ := existsUnique_highestSimple _ hD hq ht
  exact ⟨x, t, hx, (nonempty_equiv_pullback_iff _ _ _).mpr e⟩

/-- Every finite-dimensional simple module is a tensor product of a
dominant integral highest-weight module with a one-dimensional module. -/
theorem exists_equiv_tensor_oneDim (hD : D.IsFiniteType) (hq : ¬ IsOfFinOrder D.q) :
    ∃ (x : I → ℤ) (σ : U D →ₐ[k] Module.End k k), 0 ≤ x ∧
      ∃ f : V ≃ₗ[k] highestSimple D x ⊗[k] k,
        IsRepHom (Algebra.lsmul k k V)
          (tensorRep (Algebra.lsmul k k (highestSimple D x)) σ) f.toLinearMap := by
  obtain ⟨x, t, hx, ⟨e⟩⟩ := exists_equiv_signTwist V hD hq
  let X := highestSimple D x
  let f : V ≃ₗ[k] X := (e.restrictScalars k).trans (identify (signTwist D t) X).symm
  refine ⟨x, (Algebra.lsmul k k k).comp ((characterEquiv D).symm t), hx,
    f.trans (TensorProduct.rid k X).symm, ?_⟩
  intro a
  ext v
  apply (TensorProduct.rid k X).injective
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply, rid_tensorRep_character]
  change f (a • v) = signTwist D t a • f v
  change (identify (signTwist D t) X).symm (e (a • v)) = _
  rw [map_smul]
  rfl

end CatLib.QuantumGroup

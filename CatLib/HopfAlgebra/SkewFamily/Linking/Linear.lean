/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology cc485809, R1537, Lean 4.35.
-/
module

public import CatLib.HopfAlgebra.Cohomology.SkewFamily.PositivePart
public import CatLib.HopfAlgebra.QuantumPlane.Binomial
public import Mathlib.Algebra.Polynomial.Basis

/-! # Root data for a quantum linear space

No classification of the liftings is required. In the absence of edges, each
component algebra has one variable. The linking scalars between components
remain arbitrary subject to the inverse-character condition.
-/

@[expose] public section
noncomputable section
set_option maxHeartbeats 800000
open FreeAlgebra Submodule TensorProduct
namespace CatLib.HopfCohomology.Pointed

variable {m : ℕ} {k : Type*} [Field k]

/-- All distinct letters braid symmetrically. -/
def IsQuantumLinear {ι : Type*} (q : ι → ι → k) : Prop :=
  ∀ i j, i ≠ j → q i j * q j i = 1

namespace CartanTypeDatum
variable {q : Fin m → Fin m → k} (T : CartanTypeDatum q) (h : IsQuantumLinear q)

include h

theorem offDiag_eq_zero {i j : Fin m} (hij : i ≠ j) : T.C.A i j = 0 := by
  have hl : stringLength q i j = 0 := stringLength_eq_of_edge (T.diag_ne_one i)
    (T.large.ne_zero i i) (by have := T.eleven_le_orderOf i; omega) (by simp [h i j hij])
  simp [T.cartan_eq, stringMatrix, hij, hl]

theorem component_injective : Function.Injective (component T.C) :=
  fun _ _ he => eq_of_component_eq (f := id)
    (fun _ _ ha => of_not_not fun hne => ha (T.offDiag_eq_zero h hne)) he

theorem wordRoot_eq_of_linear {w : List (Fin m)} (hw : T.C.IsReducedWord w)
    (r : Fin w.length) : T.C.wordRoot w r = Finsupp.single (w.get r) 1 := by
  have hs (i : Fin m) (u : List (Fin m)) : T.C.wordProd u (Finsupp.single i 1) =
      Finsupp.single i 1 ∨ T.C.wordProd u (Finsupp.single i 1) = Finsupp.single i (-1) := by
    induction u with
    | nil => exact Or.inl rfl
    | cons a u ih =>
      rw [T.C.wordProd_cons, AddMonoidHom.comp_apply]
      rcases ih with ih | ih <;> rw [ih] <;> by_cases e : a = i
      · rw [e, T.C.rootLatticeReflection_single_self]
        exact Or.inr rfl
      · simp [T.C.rootLatticeReflection_single, T.offDiag_eq_zero h e]
      · rw [e, T.C.rootLatticeReflection_single_self, neg_neg]
        exact Or.inl rfl
      · simp [T.C.rootLatticeReflection_single, T.offDiag_eq_zero h e]
  refine (hs _ _).resolve_right fun e => ?_
  have hn := QuantumGroup.CartanDatum.IsReducedWord.wordRoot_nonneg T.C hw r
  rw [QuantumGroup.CartanDatum.wordRoot, e] at hn
  have := Finsupp.le_def.mp hn (w.get r)
  simp at this

/-- The letters of any longest word enumerate the components exactly once. -/
theorem bijective_get : Function.Bijective T.w.get := by
  refine ⟨fun r s hget => QuantumGroup.CartanDatum.IsReducedWord.wordRoot_injective
    T.C T.longest.1 ?_, fun i => ?_⟩
  · rw [T.wordRoot_eq_of_linear h T.longest.1, T.wordRoot_eq_of_linear h T.longest.1, hget]
  obtain ⟨r,hr⟩ := QuantumGroup.CartanDatum.IsLongestWord.exists_wordRoot_eq_single T.C T.longest i
  rw [T.wordRoot_eq_of_linear h T.longest.1] at hr
  exact ⟨r, Finsupp.single_left_injective one_ne_zero hr⟩

end CartanTypeDatum

namespace Linking

variable {Γ : Type*} [CommGroup Γ] {D : Datum k Γ (Fin m)} (S : Linking D)
  (hinj : Function.Injective S.comp) (hrel : S.rel = ∅)

def ordered (k : Type*) [Field k] (α : Fin m → ℕ) : FreeAlgebra k (Fin m) :=
  (List.ofFn fun i => FreeAlgebra.ι k i ^ α i).prod

theorem ordered_zero : ordered (m := m) k 0 = 1 := by simp [ordered]

theorem scale_ordered (c : Fin m → k) (α : Fin m → ℕ) :
    scaleHom c (ordered k α) = (∏ i, c i ^ α i) • ordered k α := by
  have key {n : ℕ} (f : Fin n → FreeAlgebra k (Fin m)) (a : Fin n → k)
      (ha : ∀ i, scaleHom c (f i) = a i • f i) :
      scaleHom c (List.ofFn f).prod = (∏ i, a i) • (List.ofFn f).prod := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.ofFn_succ, List.prod_cons, map_mul, ha, ih _ _ (fun i => ha i.succ),
        smul_mul_smul_comm, Fin.prod_univ_succ]
  exact key _ _ (fun i => scaleHom_ι_pow c i _)

abbrev Exps (n : ℕ) := {α : Fin m → ℕ // ∀ r, S.comp r ≠ n → α r = 0}

include hinj in
theorem ordered_eq {n : ℕ} (α : Exps S n) {i : Fin m} (hi : S.comp i = n) :
    ordered k α = FreeAlgebra.ι k i ^ α.val i :=
  ComponentBases.prod_ofFn_eq_of_ne _ _ fun j hj => by
    rw [α.2 j fun e => hj (hinj (e.trans hi.symm)), pow_zero]

theorem exp_zero {n : ℕ} (hn : ¬ ∃ i, S.comp i = n) (α : Exps S n) :
    α.val = 0 := funext fun i => α.2 i (fun e => hn ⟨i,e⟩)

include hinj hrel in
theorem independent_ordered (n : ℕ) :
    LinearIndependent k (fun α : Exps S n => S.componentMk n (ordered k α)) := by
  let f := lift k (fun i => if S.comp i = n then (Polynomial.X : Polynomial k) else 0)
  let g : S.ComponentAlgebra n →ₐ[k] Polynomial k :=
    componentLift f (by simp [hrel]) (fun i hi => by simp [f,hi])
  have he (α : Exps S n) : g (S.componentMk n (ordered k α)) = f (ordered k α) :=
    componentLift_mk _ _ _ _
  by_cases hn : ∃ i, S.comp i = n
  · obtain ⟨i,hi⟩ := hn
    apply LinearIndependent.of_comp g.toLinearMap
    have eq : g.toLinearMap ∘ (fun α : Exps S n => S.componentMk n (ordered k α)) =
        (Polynomial.basisMonomials k) ∘ (fun α : Exps S n => α.val i) := by
      funext α
      rw [Function.comp_apply, AlgHom.toLinearMap_apply, he, ordered_eq S hinj α hi,
        Function.comp_apply, Polynomial.coe_basisMonomials]
      simp [f, hi, Polynomial.X_pow_eq_monomial]
    rw [eq]
    refine (Polynomial.basisMonomials k).linearIndependent.comp _ ?_
    intro α β e
    refine Subtype.ext (funext fun j => ?_)
    by_cases hj : S.comp j = n
    · rw [hinj (hj.trans hi.symm)]
      exact e
    · rw [α.2 j hj,β.2 j hj]
  · have : Subsingleton (Exps S n) :=
      ⟨fun α β => Subtype.ext ((exp_zero S hn α).trans (exp_zero S hn β).symm)⟩
    refine (linearIndependent_subsingleton_index_iff _).mpr fun α h => ?_
    have e := congrArg g h
    rw [he, exp_zero S hn α, ordered_zero, map_one, map_zero] at e
    exact one_ne_zero e


include hinj in
theorem ordered_mul {n : ℕ} (α β : Exps S n) :
    ordered k α * ordered k β = ordered k (α.val + β.val) := by
  by_cases hn : ∃ i, S.comp i = n
  · obtain ⟨i,hi⟩ := hn
    let γ : Exps S n := ⟨α.val + β.val, fun j hj => by rw [Pi.add_apply, α.2 j hj, β.2 j hj, add_zero]⟩
    rw [ordered_eq S hinj α hi, ordered_eq S hinj β hi, ← pow_add]
    exact (ordered_eq S hinj γ hi).symm
  · rw [exp_zero S hn α, exp_zero S hn β, add_zero, ordered_zero, one_mul]

include hinj in
theorem span_ordered (n : ℕ) :
    span k (Set.range fun α : Exps S n => S.componentMk n (ordered k α)) = ⊤ := by
  let U := span k (Set.range fun α : Exps S n => S.componentMk n (ordered k α))
  have h1 : (1 : S.ComponentAlgebra n) ∈ U :=
    subset_span ⟨⟨0,fun _ _ => rfl⟩, (congrArg (S.componentMk n) ordered_zero).trans (map_one _)⟩
  have mul : ∀ a b, a ∈ U → b ∈ U → a * b ∈ U := by
    intro a b ha hb
    have h := Submodule.mul_mem_mul ha hb
    unfold U at *
    rw [span_mul_span] at h
    refine (span_le.mpr ?_) h
    rintro _ ⟨_, ⟨α, rfl⟩, _, ⟨β, rfl⟩, rfl⟩
    simp only [← map_mul, ordered_mul S hinj]
    exact subset_span ⟨⟨α.val + β.val, fun j hj => by rw [Pi.add_apply, α.2 j hj, β.2 j hj, add_zero]⟩, rfl⟩
  refine eq_top_iff.mpr ?_
  intro y hy
  clear hy
  obtain ⟨u,rfl⟩ := S.componentMk_surjective n y
  induction u using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]; exact U.smul_mem r h1
  | grade1 i =>
    by_cases hi : S.comp i = n
    · let α : Exps S n := ⟨Pi.single i 1, fun j hj => Pi.single_eq_of_ne (by rintro rfl; exact hj hi) _⟩
      refine subset_span ⟨α, congrArg (S.componentMk n) ?_⟩
      rw [ordered_eq S hinj α hi]
      simp [α]
    · rw [S.componentMk_ι n hi]; exact U.zero_mem
  | mul a b ha hb => rw [map_mul]; exact mul _ _ ha hb
  | add a b ha hb => rw [map_add]; exact U.add_mem ha hb

/-- On singleton components the only monomials are pure powers. -/
def linearBases (hinj : Function.Injective S.comp) (hrel : S.rel = ∅) :
    LeadingBases S (Fin m) (fun _ => ℤ ×ₗ Lex (Fin m → ℤ)) where
  part := S.comp
  deg := fun i => Pi.single i 1
  comp_eq i j hj := congrArg S.comp (of_not_not fun hne => hj (Pi.single_eq_of_ne hne _))
  deg_ne_zero i h := by simpa using congrFun h i
  mono := ordered k
  mono_zero := ordered_zero
  scale_mono c α := by
    rw [scale_ordered]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ h
      rw [Pi.single_eq_of_ne h.symm, mul_zero]
    · simp
  linearIndependent := independent_ordered S hinj hrel
  span_eq_top := span_ordered S hinj
  ord := fun _ =>
    { toFun := fun α => toLex (0, toLex (fun i => (α i : ℤ)))
      map_zero' := by simp; rfl
      map_add' := fun α β => by
        apply ofLex.injective
        apply Prod.ext
        · change (0 : ℤ) = 0 + 0
          simp
        · apply ofLex.injective
          funext i
          change ((α i + β i : ℕ) : ℤ) = (α i : ℤ) + β i
          simp }
  ord_injective n α β e := by
    have he : (fun i => (α.val i : ℤ)) = (fun i => (β.val i : ℤ)) :=
      congrArg (fun p : ℤ ×ₗ Lex (Fin m → ℤ) => ofLex (ofLex p).2) e
    exact Subtype.ext (funext fun i => Int.ofNat_inj.mp (congrFun he i))
  mono_mul n α β := by
    refine ⟨1, one_ne_zero, ?_⟩
    rw [one_smul, ordered_mul S hinj α β, sub_self]
    exact zero_mem _



theorem linear_weight (α : Fin m → ℕ) :
    (S.linearBases hinj hrel).weight α = α := by
  funext i
  rw [ComponentBases.weight_apply, Finset.sum_eq_single i]
  · simp [linearBases]
  · intro j _ h
    change α j * (Pi.single j 1 : Fin m → ℕ) i = 0
    rw [Pi.single_eq_of_ne h.symm, mul_zero]
  · simp

theorem ordered_single (i : Fin m) (n : ℕ) :
    ordered k (Pi.single i n) = FreeAlgebra.ι k i ^ n := by
  rw [ordered, ComponentBases.prod_ofFn_eq_of_ne _ i fun j hj => by rw [Pi.single_eq_of_ne hj, pow_zero],
    Pi.single_eq_same]

theorem leftD_ι_pow (q : Fin m → Fin m → k) (i j : Fin m) (n : ℕ) :
    leftD q j (FreeAlgebra.ι k i ^ (n + 1)) =
      if i = j then (∑ r ∈ Finset.range (n + 1), q i i ^ r) • FreeAlgebra.ι k i ^ n else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ _ (n + 1), leftD_mul, ih, leftD_ι, scaleHom_ι_pow]
    by_cases h : i = j
    · subst h
      rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl, mul_one, smul_mul_assoc, ← pow_succ, ← add_smul,
        Finset.sum_range_succ (n := n + 1)]
    · simp [h]

theorem derivations_pow {q : Fin m → Fin m → k} (i j : Fin m)
    (hne : q i i ≠ 1) (hp : 0 < orderOf (q i i)) :
    leftD q j (FreeAlgebra.ι k i ^ orderOf (q i i)) = 0 ∧
    rightD q j (FreeAlgebra.ι k i ^ orderOf (q i i)) = 0 := by
  have hz := (geom_sum_eq_zero_iff_orderOf_dvd hne).mpr (dvd_refl (orderOf (q i i)))
  generalize orderOf (q i i) = n at hp hz ⊢
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  rw [leftD_ι_pow, rightD_ι_pow]
  simp [hz]

/-- In rank-one components the normal elements are pure powers of the letters. -/
def linearPowers (T : CartanTypeDatum D.braiding) :
    RootPowers (S.linearBases hinj hrel) where
  l i := orderOf (D.braiding i i)
  l_pos i := by have := T.eleven_le_orderOf i; omega
  Z i := FreeAlgebra.ι k i ^ orderOf (D.braiding i i)
  isEigen i := by
    rw [← ordered_single]
    exact (S.linearBases hinj hrel).toComponentBases.isEigen_mono _
  lead i := by
    refine ⟨1, one_ne_zero, ?_⟩
    rw [one_smul, ← ordered_single]
    rw [show (S.linearBases hinj hrel).mono = ordered k from rfl, sub_self]
    exact Submodule.zero_mem _
  mul_ι r i hi := by
    have e : i = r := hinj hi
    subst i
    rw [linear_weight, Finset.prod_eq_single r]
    · rw [Pi.single_eq_same, pow_orderOf_eq_one, one_smul, ← pow_succ, ← pow_succ']
    · intro j _ hj
      rw [Pi.single_eq_of_ne hj,pow_zero]
    · simp
  leftD_eq_zero r j := by
    rw [(derivations_pow r j (T.diag_ne_one r) (by have := T.eleven_le_orderOf r; omega)).1,
      map_zero]
  rightD_eq_zero r j := by
    rw [(derivations_pow r j (T.diag_ne_one r) (by have := T.eleven_le_orderOf r; omega)).2,
      map_zero]

end Linking

section
universe u
variable {k : Type u} [Field k] {Γ : Type*} [CommGroup Γ] {D : Datum k Γ (Fin m)}
  (T : CartanTypeDatum D.braiding)

/-- Construct the positive-part data, including the braided binomial identity,
in every rank when the Cartan diagram has no edges. -/
def CartanTypeDatum.positivePBW_of_isQuantumLinear (h : IsQuantumLinear D.braiding) :
    T.PositivePBW := by
  let e := Equiv.ofBijective T.w.get (T.bijective_get h)
  have hi (i) : T.w.get (e.symm i) = i := e.apply_symm_apply _
  have hinj : Function.Injective T.unlinked.comp := T.component_injective h
  have hrel : T.unlinked.rel = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr ?_
    rintro _ ⟨i,j,hij,hc,-⟩
    exact hij (hinj hc)
  refine {
    m := m
    index := e.symm
    basis := T.unlinked.linearBases hinj hrel
    part := fun i => by rw [hi]; rfl
    v := FreeAlgebra.ι k
    homogeneous := ?_
    ordered := fun _ => rfl
    powers := T.unlinked.linearPowers hinj hrel T
    exponent := fun i => by rw [CartanTypeDatum.rootOrder,hi]; rfl
    power := fun _ => rfl
    expansion := ?_ }
  · intro r
    change FreeAlgebra.ι k r ∈ freePiece k (fun i => (((Pi.single r 1 : Fin m → ℕ) i) : ℤ))
    convert ι_mem_freePiece (k := k) r using 2
    funext i
    by_cases e : i = r <;> simp [e]
  · intro A _ _ x y hxy _ r
    let : NeZero (orderOf (D.braiding r r)) := ⟨by have := T.eleven_le_orderOf r; omega⟩
    simp only [map_pow, lift_ι_apply, Pi.add_apply, Linking.linearPowers]
    rw [QuantumPlane.add_pow_root (IsPrimitiveRoot.orderOf (D.braiding r r)) (hxy r r),
      add_sub_cancel_left, sub_self]
    exact zero_mem _

variable {H : Type u} [Ring H] [Bialgebra k H] (F : SkewFamily k H Γ (Fin m))
  [IsAlgClosed k] [CharZero k] [FiniteDimensional k H] [Finite Γ]

/-- The presentation exists for every quantum linear space, including nonzero linking. -/
theorem SkewFamily.rootPresentation_of_isQuantumLinear (T : CartanTypeDatum F.braiding)
    (hΓ : ∀ p : ℕ, p.Prime → p < 11 → ¬p ∣ Nat.card Γ) (h : IsQuantumLinear F.braiding) :
    Nonempty (SkewFamily.RootPresentation T) := by
  obtain ⟨lam,hlam,hS⟩ := T.exists_isRealisation hΓ
  exact ⟨SkewFamily.rootPresentation (T.positivePBW_of_isQuantumLinear h) hS⟩

end
end CatLib.HopfCohomology.Pointed

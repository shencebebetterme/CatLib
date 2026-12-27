/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.HopfAlgebra.Quantum.SchurWeyl.Decomposition
public import CatLib.HopfAlgebra.Quantum.GLHighest

@[expose] public section
/-! # Weights on tensor powers

The height of a word increases by one under a nonzero simple raising
operator. A word of maximal height in a stable subspace supplies a
highest vector.
-/

noncomputable section
open scoped TensorProduct
namespace CatLib.QuantumSchurWeyl
open QuantumGroup QuantumGroup.GL HeckeAlgebra.WordOperators
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

/-- Integral height, normalized to be zero on a constant word of zeros. -/
def level {N n : ℕ} (f : Fin n → Fin N) : ℤ :=
  ∑ a : Fin N, -(a.val : ℤ) * letterCount f a

variable {K : Type*} [Field K] {m n : ℕ} (q : Kˣ) (ok : (q:K) ≠ (q:K)⁻¹)
local notation "N" => (m + 1)
local notation "L" => lattice q m ok

/-- The action of a Cartan generator on the tensor of a word. -/
theorem tensorPowerRep_K_word (a : Fin N) (f : Fin n → Fin N) :
    Hopf.tensorPowerRep (vectorRep q m ok) n
        ((L).toral (Pi.single a 1)) ((wordEquiv K N n).symm (bas f)) =
      (q : K) ^ letterCount f a • (wordEquiv K N n).symm (bas f) := by
  apply (wordEquiv K N n).injective
  rw [map_smul, LinearEquiv.apply_symm_apply, wordEquiv_symm_bas, ← toWords_bas,
    conj_tensorPowerRep_K, cartan, diagonal_bas]

/-- The weight vectors of weight `f` in a subspace. -/
def IsWeightVector (W : Submodule K (⨂[K]^n (Fin N → K))) (f : Fin n → Fin N)
    (l : ⨂[K]^n (Fin N → K)) : Prop :=
  l ∈ W ∧ l ≠ 0 ∧ ∀ a, Hopf.tensorPowerRep (vectorRep q m ok) n
    ((L).toral (Pi.single a 1)) l = (q : K) ^ letterCount f a • l

/-- A simultaneous eigenvector of the Cartan generators has the weight of a word. -/
theorem exists_word_of_eigenvector (hq : ∀ d : ℕ, 0 < d → (q:K)^d ≠ 1) {l : ⨂[K]^n (Fin N → K)} (hl : l ≠ 0) (z : Fin N → ℤ)
    (h : ∀ a, Hopf.tensorPowerRep (vectorRep q m ok) n
      ((L).toral (Pi.single a 1)) l = (q : K) ^ z a • l) :
    ∃ g : Fin n → Fin N, ∀ a, (letterCount g a : ℤ) = z a := by
  classical
  have hw : wordEquiv K N n l ≠ 0 := fun h0 => hl ((wordEquiv K N n).map_eq_zero_iff.1 h0)
  obtain ⟨g, hg⟩ := Finsupp.support_nonempty_iff.2 hw
  refine ⟨g, fun a => weight_injective hq ?_⟩
  have hc : ∀ y : (Fin n → Fin N) →₀ K,
      cartan (q : K) a y g = (q : K) ^ letterCount g a * y g := by
    intro y
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, Finsupp.add_apply, hx, hy, Finsupp.add_apply, mul_add]
    | single f c =>
      have hs : (Finsupp.single f c : (Fin n → Fin N) →₀ K) = c • bas f := by simp [bas]
      rw [hs, map_smul, cartan, diagonal_bas, Finsupp.smul_apply, Finsupp.smul_apply,
        Finsupp.smul_apply, bas_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      split_ifs with hfg
      · subst hfg; ring
      · simp
  have e : cartan (q : K) a (wordEquiv K N n l) = (q : K) ^ z a • wordEquiv K N n l := by
    rw [← conj_tensorPowerRep_K q ok a]
    simp [toWords, LinearEquiv.conjAlgEquiv_apply, h a]
  have e' := congrArg (fun y : (Fin n → Fin N) →₀ K => y g) e
  simp only [hc, Finsupp.smul_apply, smul_eq_mul] at e'
  rw [weight_eq, weight_eq, zpow_natCast]
  exact mul_right_cancel₀ (Finsupp.mem_support_iff.1 hg) e'

/-- In an invariant subspace there is, at or above the level of any weight, a weight with a
vector killed by the raising generators; a weight whose level is not exceeded has one itself. -/
theorem exists_highest_weight (hq : ∀ d : ℕ, 0 < d → (q:K)^d ≠ 1) {W : Submodule K (⨂[K]^n (Fin N → K))}
    (hW : ∀ (x : AlgebraOf q m ok), ∀ w ∈ W,
      Hopf.tensorPowerRep (vectorRep q m ok) n x w ∈ W)
    {r : Fin n → Fin N} (hr : ∃ l, IsWeightVector q ok W r l) :
    ∃ f : Fin n → Fin N, level r ≤ level f ∧
      (∃ l, IsWeightVector q ok W f l ∧ ∀ i, Hopf.tensorPowerRep
        (vectorRep q m ok) n ((L).ofRoot (E (Datum.typeA q m ok) i)) l = 0) ∧
      (level f ≤ level r → ∃ l, IsWeightVector q ok W r l ∧ ∀ i, Hopf.tensorPowerRep
        (vectorRep q m ok) n ((L).ofRoot (E (Datum.typeA q m ok) i)) l = 0) := by
  classical
  set π := Hopf.tensorPowerRep (vectorRep q m ok) n
  have kill : ∀ (f : Fin n → Fin N) (l : ⨂[K]^n (Fin N → K)), IsWeightVector q ok W f l →
      (∀ g l', IsWeightVector q ok W g l' → level g ≤ level f) →
      ∀ i, π ((L).ofRoot (E (Datum.typeA q m ok) i)) l = 0 := by
    intro f l hl hmax i
    by_contra hne
    have hpair : ∀ a : Fin N, (L).pairing i (Pi.single a 1) =
        (if a = i.castSucc then 1 else 0) - if a = i.succ then 1 else 0 := by
      intro a
      change (Pi.single a 1 : Fin N → ℤ) (i.castSucc) - (Pi.single a 1 : Fin N → ℤ) (i.succ) = _
      rw [Pi.single_apply, Pi.single_apply]
      simp only [eq_comm]
    have heig : ∀ a, π ((L).toral (Pi.single a 1))
        (π ((L).ofRoot (E (Datum.typeA q m ok) i)) l) =
          (q : K) ^ ((L).pairing i (Pi.single a 1) + letterCount f a) •
            π ((L).ofRoot (E (Datum.typeA q m ok) i)) l := by
      intro a
      rw [← Module.End.mul_apply, ← map_mul, LatticeDatum.toral_mul_E, map_smul, LinearMap.smul_apply, map_mul,
        Module.End.mul_apply, hl.2.2 a, map_smul, smul_smul, weight_eq,
        zpow_add₀ q.ne_zero, zpow_natCast]
      rfl
    obtain ⟨g, hg⟩ := exists_word_of_eigenvector q ok hq hne _ heig
    have hle := hmax g _ ⟨hW _ _ hl.1, hne, fun a => by
      rw [heig a, ← zpow_natCast (q : K) (letterCount g a), hg a]⟩
    have h1 : level g = level f + 1 := by
      rw [level, level]
      simp only [hg, hpair, mul_add, Finset.sum_add_distrib, mul_sub, Finset.sum_sub_distrib,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      simp only [Fin.val_castSucc, Fin.val_succ]
      push_cast
      ring
    omega
  obtain ⟨f, hf, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun g => ∃ l, IsWeightVector q ok W g l) level
    ⟨r, Finset.mem_filter.2 ⟨Finset.mem_univ _, hr⟩⟩
  have hmax' : ∀ g l, IsWeightVector q ok W g l → level g ≤ level f := fun g l hl =>
    hmax g (Finset.mem_filter.2 ⟨Finset.mem_univ _, l, hl⟩)
  obtain ⟨l, hl⟩ := (Finset.mem_filter.1 hf).2
  refine ⟨f, hmax r (Finset.mem_filter.2 ⟨Finset.mem_univ _, hr⟩), ⟨l, hl, kill f l hl hmax'⟩,
    fun hle => ?_⟩
  obtain ⟨l', hl'⟩ := hr
  exact ⟨l', hl', kill r l' hl' fun g k hk => (hmax' g k hk).trans hle⟩

end CatLib.QuantumSchurWeyl

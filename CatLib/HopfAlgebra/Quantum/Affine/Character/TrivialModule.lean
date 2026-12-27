/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.HopfAlgebra.Quantum.Affine.Character.QCharacter
public import CatLib.HopfAlgebra.Quantum.Affine.Lowering.ExpCoeff
public import CatLib.HopfAlgebra.Quantum.Affine.GrothendieckGroup

@[expose] public section
namespace CatLib

/-!
# The q-character of the trivial module

The trivial module is a type 1 module, and its q-character is `1`: the commutators of the currents
force the modes `φ^±_{i,n}`, `n ≠ 0`, to vanish.
-/

open Module

namespace QuantumGroup.QuantumAffine

open _root_.CatLib.AffineCharacters

section
variable {I : Type*} (C : CartanDatum I) (q : ℂˣ)

/-- The values of the trivial representation. -/
def trivialGen : Gen I → ℂ
  | .inl _ => 0
  | .inr (.inl _) => 0
  | .inr (.inr (.inl _)) => 1
  | .inr (.inr (.inr _)) => 1

/-- The central powers act by `1`. -/
theorem trivial_freeCPow (n : ℤ) :
    FreeAlgebra.lift ℂ (trivialGen (I := I)) (freeCPow n) = 1 := by
  unfold freeCPow freeC
  split <;> simp [trivialGen]

/-- The Cartan–Drinfeld elements act by `δ_{n,0}`. -/
theorem trivial_freePhi (s : ℤˣ) (i : I) (n : ℤ) :
    FreeAlgebra.lift ℂ (trivialGen (I := I)) (freePhi C q s i n) = if n = 0 then 1 else 0 := by
  rw [freePhi]
  split
  · next h =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp [expCoeff_zero, freeK, trivialGen]
    · rw [ite_eq_right hn, map_mul, map_expCoeff]
      have hz : ∀ (a : ℕ → ℂ) (N : ℕ), N ≠ 0 → (∀ m, a m = 0) → expCoeff a N = 0 := by
        intro a N hN ha
        refine Finset.sum_eq_zero fun l _ => ?_
        have : (PowerSeries.mk fun m => if m = 0 then 0 else a m) = 0 := by ext m; simp [ha]
        rw [this]
        rcases l with _ | l <;> simp [hN]
      rw [hz _ _ (by rcases Int.units_eq_one_or s with rfl | rfl <;> simp at h ⊢ <;> omega)
        (fun m => by split <;> simp [freeH, trivialGen]), mul_zero]
  · next h =>
    rw [map_zero, ite_eq_right]
    rintro rfl
    simp at h

/-- The trivial representation: `x, h ↦ 0` and `k, c^{1/2} ↦ 1`. -/
noncomputable def trivialHom : QuantumAffine C q →ₐ[ℂ] ℂ :=
  lift (trivialGen (I := I)) (by
    rintro u w (⟨s, rfl, rfl⟩ | ⟨a, rfl, rfl⟩ | ⟨s, i, rfl, rfl⟩ | ⟨i, j, rfl, rfl⟩ |
      ⟨i, j, r, rfl, rfl⟩ | ⟨s, i, j, r, rfl, rfl⟩ | ⟨i, j, r, t, rfl, rfl⟩ |
      ⟨s, i, j, r, l, rfl, rfl⟩ | ⟨s, i, j, r, l, rfl, rfl⟩ | ⟨i, r, l, rfl, rfl⟩ |
      ⟨i, j, r, l, hij, rfl, rfl⟩ | ⟨s, i, j, r, l, hij, rfl, rfl⟩)
    · simp [freeC, trivialGen]
    · simp [mul_comm]
    · simp [freeK, trivialGen]
    · simp [mul_comm]
    · simp [mul_comm]
    · simp [freeX, trivialGen]
    · split <;> simp [freeH, trivialGen, trivial_freeCPow]
    · simp [freeH, freeX, trivialGen]
    · simp [freeX, trivialGen]
    · simp [freeX, trivialGen, trivial_freePhi, trivial_freeCPow]
    · simp [freeX, trivialGen]
    · simp [freeSerre, freeX, trivialGen])

end

section
variable {I : Type} (C : CartanDatum I) (q : ℂˣ)
/-- The trivial one-dimensional module: every `k_i` fixes it and every `x^±_{i,r}` kills it.

See more: frenkel-reshetikhin-q-characters-representations p.12
See more: standard textbooks
Convention: for `q_i ≠ ±1` (the sources take q not a root of unity) the other generators are forced: `c^{1/2}` fixes a type 1 module and each `φ^±_{i,n}`, `n ≠ 0`, is a multiple of a commutator of the `x^±`. For `q_i = ±1`, outside that domain, nothing is asked of the `h_{i,r}`. -/
def IsTrivialModule (V : TypeOneModule C q) : Prop :=
  Module.finrank ℂ V = 1 ∧ ∀ (v : V) (i : I), k C q 1 i • v = v ∧ ∀ s r, x C q s i r • v = 0

end

variable {I : Type} {C : CartanDatum I} {q : ℂˣ}

/-- The trivial module exists. -/
theorem exists_isTrivialModule : ∃ V : TypeOneModule C q, IsTrivialModule C q V := by
  let : Module (QuantumAffine C q) ℂ := Module.compHom ℂ (trivialHom C q).toRingHom
  have hval : ∀ (g : Gen I) (z : ℂ), mk C q (FreeAlgebra.ι ℂ g) • z = trivialGen g * z :=
    fun g z => by
      change trivialHom C q (mk C q (FreeAlgebra.ι ℂ g)) * z = _
      rw [trivialHom, lift_mk, FreeAlgebra.lift_ι_apply]
  have : IsScalarTower ℂ (QuantumAffine C q) ℂ := ⟨fun c u z => by
    change trivialHom C q (c • u) * z = c * (trivialHom C q u * z)
    rw [map_smul, smul_eq_mul, mul_assoc]⟩
  refine ⟨⟨ℂ, ⟨fun v => (hval (.inr (.inr (.inr 1))) v).trans (one_mul v),
    eq_top_iff.2 fun v _ => Submodule.mem_iSup_of_mem 0 ?_⟩⟩, finrank_self ℂ, fun v i =>
      ⟨(hval (.inr (.inr (.inl (1, i)))) v).trans (one_mul v),
        fun s r => (hval (.inl (s, i, r)) v).trans (zero_mul v)⟩⟩
  intro i
  exact (hval (.inr (.inr (.inl (1, i)))) v).trans (by simp [trivialGen])


/-- Where every `k_i` acts as the identity and every `x^±_{i,r}` as zero, every mode of the
Cartan series acts as on the monomial `1`, whatever the dimension. -/
theorem cartan_apply_of_act_trivial (hq' : ∀ i, (qPow C q i : ℂ) - (qPow C q i : ℂ)⁻¹ ≠ 0)
    (V : TypeOneModule C q) (hV : ∀ (v : V) i, k C q 1 i • v = v ∧ ∀ s r, x C q s i r • v = 0)
    (y : CartanIndex I) (v : V) :
    (loopAction C q V V.typeOne.1 hq').cartan y v =
      monomialEigen C.d q (0 : I × ℂˣ →₀ ℤ) y • v := by
  set A := loopAction C q V V.typeOne.1 hq'
  have hzero : ∀ i (v : V), A.cartan (.inl (i, 0)) v = v := fun i v => by
    change phiMode C q V 1 i 0 v = v
    simpa [phiMode, phi_zero] using! (hV v i).1
  have hzero' : ∀ i (v : V), A.cartan (.inr (i, 0)) v = v := fun i v => by
    have h := LinearMap.congr_fun (A.cartan_zero_mul i) v
    rw [End.mul_apply, End.one_apply, hzero] at h
    exact h
  have hx : ∀ s i r (v : V), x C q s i r • v = 0 := fun s i r v => (hV v i).2 s r
  have hdiff : ∀ i n, cartanDifference A.cartan i n v = 0 := fun i n => by
    have h := LinearMap.congr_fun (isFull_loopAction V.typeOne.1 hq' i n 0) v
    rw [add_zero] at h
    rw [← h]
    simp [loopAction, hx]
  rcases y with ⟨i, n⟩ | ⟨i, n⟩ <;> rcases n with - | n
  · simpa [monomialEigen] using! hzero i v
  · have := hdiff i ((n + 1 : ℕ) : ℤ)
    rw [cartanDifference, ite_eq_left (by omega), ite_eq_right (by omega), sub_zero, Int.toNat_natCast]
      at this
    simpa [monomialEigen] using! this
  · simpa [monomialEigen, monomialSeriesInfty] using! hzero' i v
  · have := hdiff i (-((n + 1 : ℕ) : ℤ))
    rw [cartanDifference, ite_eq_right (by omega), ite_eq_left (by omega), zero_sub, neg_neg,
      Int.toNat_natCast, LinearMap.neg_apply, neg_eq_zero] at this
    simpa [monomialEigen, monomialSeriesInfty] using! this

/-- On a trivial module every mode of the Cartan series acts as on the monomial `1`. -/
theorem cartan_apply_of_isTrivialModule (hq' : ∀ i, (qPow C q i : ℂ) - (qPow C q i : ℂ)⁻¹ ≠ 0)
    (V : TypeOneModule C q) (hV : IsTrivialModule C q V) (y : CartanIndex I) (v : V) :
    (loopAction C q V V.typeOne.1 hq').cartan y v =
      monomialEigen C.d q (0 : I × ℂˣ →₀ ℤ) y • v :=
  cartan_apply_of_act_trivial hq' V hV.2 y v

/-- The q-character of the trivial module is `1`. -/
theorem qCharacter_of_isTrivialModule (hq : ¬ IsOfFinOrder q) (V : TypeOneModule C q)
    (hV : IsTrivialModule C q V) : qCharacter C q V = 1 := by
  classical
  set hq' := qPow_sub_inv_ne_zero (C := C) hq
  set A := loopAction C q V V.typeOne.1 hq'
  have hmode : ∀ y (v : V), A.cartan y v = monomialEigen C.d q (0 : I × ℂˣ →₀ ℤ) y • v :=
    cartan_apply_of_isTrivialModule hq' V hV
  have htop : A.lSpace (monomialEigen C.d q (0 : I × ℂˣ →₀ ℤ)) = ⊤ :=
    eq_top_iff.2 fun v _ => (Submodule.mem_iInf _).2 fun y =>
      End.eigenspace_le_maxGenEigenspace (End.mem_eigenspace_iff.2 (hmode y v))
  refine AddMonoidAlgebra.ext (Finsupp.ext fun m => ?_)
  rw [coeff_qCharacter V.typeOne hq, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single]
  rcases eq_or_ne m 0 with rfl | hm
  · rw [htop, finrank_top, hV.1, Finsupp.single_eq_same, Nat.cast_one]
  · rw [Finsupp.single_eq_of_ne hm, Nat.cast_eq_zero, Submodule.finrank_eq_zero, eq_bot_iff]
    intro v hv
    refine Submodule.disjoint_def.mp (A.iSupIndep_lSpace _) v hv
      (le_biSup A.lSpace (show monomialEigen C.d q (0 : I × ℂˣ →₀ ℤ) ∈
        {p | p ≠ monomialEigen C.d q m} from fun he =>
          hm (monomialEigen_injective C.pos hq he.symm))
        (htop.symm ▸ Submodule.mem_top))

end QuantumGroup.QuantumAffine

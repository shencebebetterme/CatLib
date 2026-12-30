/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology cc485809, R1537, Lean 4.35.
-/
module

public import CatLib.HopfAlgebra.Cohomology.SkewFamily.Cartan

/-! # Evaluation of the positive-part power identities

The input here only concerns a Serre algebra. It is independent of the
ambient finite-dimensional Hopf algebra. Substitution of the two tensor
summands of the coproduct recovers the triangularity condition for any
skew family satisfying the relations, including nonzero linking parameters.
-/

@[expose] public section
noncomputable section
set_option maxHeartbeats 800000
open FreeAlgebra TensorProduct
namespace CatLib.HopfCohomology.Pointed

universe u
variable {k H : Type u} [Field k] [Ring H] [Bialgebra k H] {ι : Type}
  [DecidableEq ι] {Γ : Type*} [CommGroup Γ]

/-- A generator has the degree of its letter. -/
theorem ι_mem_freePiece (i : ι) :
    FreeAlgebra.ι k i ∈ freePiece k (Pi.single i (1 : ℤ)) := by
  simpa [wordProd, wordDegree_cons] using wordProd_mem_freePiece (k := k) [i]

/-- One has degree zero. -/
theorem one_mem_freePiece : (1 : FreeAlgebra k ι) ∈ freePiece k (0 : ι → ℤ) := by
  simpa using wordProd_mem_freePiece (k := k) ([] : List ι)

/-- The degree of a power. -/
theorem pow_mem_freePiece {v : ι → ℤ} {u : FreeAlgebra k ι} (hu : u ∈ freePiece k v) (n : ℕ) :
    u ^ n ∈ freePiece k (n • v) := by
  induction n with
  | zero => simpa using one_mem_freePiece
  | succ n ih => rw [pow_succ, succ_nsmul]; exact mul_mem_freePiece ih hu

/-- The degree of an ordered product. -/
theorem prod_ofFn_mem_freePiece {n : ℕ} {v : Fin n → ι → ℤ} {u : Fin n → FreeAlgebra k ι}
    (h : ∀ r, u r ∈ freePiece k (v r)) : (List.ofFn u).prod ∈ freePiece k (∑ r, v r) := by
  induction n with
  | zero => simpa using one_mem_freePiece
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, Fin.sum_univ_succ]
    exact mul_mem_freePiece (h 0) (ih fun r => h r.succ)

theorem adString_mem_freePiece (q : ι → ι → k) (i j : ι) (n : ℕ) :
    adString q i j n ∈ freePiece k (n • Pi.single i (1 : ℤ) + Pi.single j 1) := by
  induction n with
  | zero => simpa [adString] using ι_mem_freePiece j
  | succ n ih =>
    rw [adString, adL_apply, succ_nsmul, add_right_comm]
    refine sub_mem ?_ (mul_mem_freePiece (scaleHom_mem_freePiece _ ih) (ι_mem_freePiece i))
    have h := mul_mem_freePiece (ι_mem_freePiece i) ih
    rwa [add_comm] at h

variable [Fintype ι]

namespace SkewFamily
variable (F : SkewFamily k H Γ ι)

/-- First summands of the simple coproducts. -/
def deltaLeft (i : ι) : H ⊗[k] H := F.x i ⊗ₜ 1

/-- Second summands of the simple coproducts. -/
def deltaRight (i : ι) : H ⊗[k] H := F.group (F.g i) ⊗ₜ F.x i

omit [DecidableEq ι] [Fintype ι] in
theorem lift_deltaLeft (u : FreeAlgebra k ι) :
    FreeAlgebra.lift k F.deltaLeft u = F.lift u ⊗ₜ (1 : H) := by
  have he : FreeAlgebra.lift k F.deltaLeft = Algebra.TensorProduct.includeLeft.comp F.lift :=
    FreeAlgebra.hom_ext (funext fun i => by simp [deltaLeft])
  rw [he]
  rfl

omit [DecidableEq ι] [Fintype ι] in
theorem lift_deltaSum (u : FreeAlgebra k ι) :
    FreeAlgebra.lift k (F.deltaLeft + F.deltaRight) u = Coalgebra.comul (F.lift u) := by
  have he : FreeAlgebra.lift k (F.deltaLeft + F.deltaRight) =
      (Bialgebra.comulAlgHom k H).comp F.lift :=
    FreeAlgebra.hom_ext (funext fun i => by simp [deltaLeft,deltaRight,F.comul_x])
  rw [he]
  rfl

omit [DecidableEq ι] [Fintype ι] in
theorem deltaRight_mul_deltaLeft (i j : ι) :
    F.deltaRight i * F.deltaLeft j = F.braiding i j • (F.deltaLeft j * F.deltaRight i) := by
  simp only [deltaLeft, deltaRight, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
    F.group_mul_x, smul_tmul']
  rfl

/-- The torus factor on the right summand is determined by degree. -/
theorem lift_deltaRight {d : ι → ℤ} {u : FreeAlgebra k ι} (hu : u ∈ freePiece k d) :
    FreeAlgebra.lift k F.deltaRight u = F.group (∏ i, F.g i ^ d i) ⊗ₜ F.lift u := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨w, rfl, rfl⟩ := hu
    induction w with
    | nil => simp [Algebra.TensorProduct.one_def]
    | cons i w ih =>
      rw [wordProd_cons, map_mul, lift_ι_apply, deltaRight, ih, Algebra.TensorProduct.tmul_mul_tmul,
        map_mul, F.lift_ι, ← map_mul, wordDegree_cons]
      simp only [Pi.add_apply, zpow_add, Finset.prod_mul_distrib]
      rw [Finset.prod_eq_single (f := fun j => F.g j ^ (Pi.single i 1 : ι → ℤ) j) i]
      · simp
      · intro j _ hj
        rw [Pi.single_eq_of_ne hj, zpow_zero]
      · simp
  | zero => simp
  | add u v _ _ hu hv => rw [map_add, hu, hv, map_add, tmul_add]
  | smul s u _ hu => rw [map_smul, hu, map_smul, tmul_smul]

end SkewFamily

namespace CartanTypeDatum

variable {D : Datum k Γ ι} (T : CartanTypeDatum D.braiding)

/-- The relations and the algebras of the individual components do not depend
on linking scalars. We impose the polynomial identities before linking. -/
def unlinked := T.linking 0 (by simp)

/-- Leading bases and identities internal to the quantum Serre algebras.
The last identity tests a pair of braided commuting tuples in an arbitrary
algebra. It has no reference to a Hopf algebra, a lifting, or cohomology. -/
structure PositivePBW where
  /-- The monomials may use any enumeration of the roots. -/
  m : ℕ
  /-- Identification with the positions of a longest word. -/
  index : Fin m ≃ Fin T.w.length
  /-- A leading basis indexed by the positions of the longest word. -/
  basis : T.unlinked.LeadingBases (Fin m) (fun _ => ℤ ×ₗ Lex (Fin m → ℤ))
  /-- The position of each letter determines its component. -/
  part : ∀ r, basis.part r = component T.C (T.w.get (index r))
  /-- Root vectors in the free algebra. -/
  v : Fin m → FreeAlgebra k ι
  /-- The root vectors have the specified degree. -/
  homogeneous : ∀ r, v r ∈ freePiece k (fun i => (basis.deg r i : ℤ))
  /-- The ordered products are the monomials of the basis. -/
  ordered : ∀ α, basis.mono α = (List.ofFn fun r => v r ^ α r).prod
  /-- Normality in the component and vanishing of the skew derivations. -/
  powers : Linking.RootPowers basis
  /-- The exponent of a root. -/
  exponent : ∀ r, powers.l r = T.rootOrder (index r)
  /-- The corresponding normal element. -/
  power : ∀ r, powers.Z r = v r ^ powers.l r
  /-- Triangular expansion in the braided tensor square. -/
  expansion : ∀ {A : Type u} [Ring A] [Algebra k A] (x y : ι → A),
    (∀ i j, y i * x j = D.braiding i j • (x j * y i)) →
    (∀ u ∈ T.serreRelations, lift k x u = 0 ∧ lift k y u = 0) →
    ∀ r, lift k (x + y) (v r ^ powers.l r) - lift k x (v r ^ powers.l r) -
      lift k y (v r ^ powers.l r) ∈
      Submodule.span k {z | ∃ b c : Fin m → ℕ, b ≠ 0 ∧ c ≠ 0 ∧
        (∀ i, ∑ s, (b s + c s) * basis.deg s i = basis.deg r i) ∧
        z = lift k y (basis.mono (powers.l r • b)) * lift k x (basis.mono (powers.l r • c))}

namespace PositivePBW
variable {T} (P : T.PositivePBW)

/-- Linking has no effect on the individual component bases. -/
def linkedBases (lam : ι → ι → k) (hlam : ∀ i j, lam i j ≠ 0 → D.χ i * D.χ j = 1) :
    (T.linking lam hlam).LeadingBases (Fin P.m) (fun _ => ℤ ×ₗ Lex (Fin P.m → ℤ)) :=
  { P.basis with
    toComponentBases := { P.basis.toComponentBases with
      linearIndependent := P.basis.linearIndependent
      span_eq_top := P.basis.span_eq_top }
    ord_injective := P.basis.ord_injective
    mono_mul := P.basis.mono_mul }

/-- Nor does it affect the normal powers in a component. -/
def linkedPowers (lam : ι → ι → k) (hlam : ∀ i j, lam i j ≠ 0 → D.χ i * D.χ j = 1) :
    Linking.RootPowers (P.linkedBases lam hlam) :=
  { P.powers with
    isEigen := P.powers.isEigen
    lead := P.powers.lead
    mul_ι := P.powers.mul_ι
    leftD_eq_zero := P.powers.leftD_eq_zero
    rightD_eq_zero := P.powers.rightD_eq_zero }

theorem mono_mem (α : Fin P.m → ℕ) :
    P.basis.mono α ∈ freePiece k (fun i => ((∑ s, α s * P.basis.deg s i : ℕ) : ℤ)) := by
  rw [P.ordered]
  have h := prod_ofFn_mem_freePiece fun r => pow_mem_freePiece (P.homogeneous r) (α r)
  have he : (∑ r, α r • fun i => (P.basis.deg r i : ℤ)) =
      fun i => ((∑ s, α s * P.basis.deg s i : ℕ) : ℤ) := by
    funext i
    simp
  rwa [he] at h

end PositivePBW
end CartanTypeDatum

namespace SkewFamily
variable {F : SkewFamily k H Γ ι} {T : CartanTypeDatum F.braiding}
  (P : T.PositivePBW) {lam : ι → ι → k} {hlam : ∀ i j, lam i j ≠ 0 → F.χ i * F.χ j = 1}

/-- The two summands of a coproduct satisfy the same homogeneous relations. -/
theorem delta_rel (h : (T.linking lam hlam).IsRealisation (Nat.card ι) F.group F.x)
    (u : FreeAlgebra k ι) (hu : u ∈ T.serreRelations) :
    FreeAlgebra.lift k F.deltaLeft u = 0 ∧ FreeAlgebra.lift k F.deltaRight u = 0 := by
  have hz : F.lift u = 0 := h.rel u hu
  obtain ⟨i,j,-,-,rfl⟩ := hu
  rw [lift_deltaLeft, lift_deltaRight (F := F) (adString_mem_freePiece _ _ _ _), hz,
    zero_tmul, tmul_zero]
  exact ⟨rfl,rfl⟩

/-- Evaluate the positive-part basis on the given family. -/
def rootPresentation
    (h : (T.linking lam hlam).IsRealisation (Nat.card ι) F.group F.x) :
    RootPresentation T where
  lam := lam
  linked := hlam
  realises := h
  m := P.m
  basis := P.linkedBases lam hlam
  powers := P.linkedPowers lam hlam
  v := P.v
  power_eq := P.power
  prod_eq := Fintype.prod_equiv P.index P.powers.l T.rootOrder P.exponent
  triangular := {
    large := T.large
    cartan := ⟨_, T.isCartan⟩
    mono_eq := P.ordered
    orderOf_diag := by
      intro r i hi
      change orderOf (F.braiding i i) = P.powers.l r
      rw [P.exponent]
      exact (T.rootOrder_eq ((P.part r).symm.trans (P.basis.comp_eq r i hi).symm)).symm
    comul_pow := by
      intro r
      have hpow := P.expansion F.deltaLeft F.deltaRight F.deltaRight_mul_deltaLeft (delta_rel h) r
      have he : ∏ i, F.g i ^ ((P.powers.l r • fun i => (P.basis.deg r i : ℤ)) i) =
          F.rootGroup P.basis.toComponentBases (P.powers.l r) r := by
        simp only [Pi.smul_apply, nsmul_eq_mul, ← Nat.cast_mul, zpow_natCast, rootGroup]
      rw [lift_deltaSum, lift_deltaLeft,
        lift_deltaRight (F := F) (pow_mem_freePiece (P.homogeneous r) _), he, map_pow] at hpow
      refine (Submodule.span_le.mpr ?_) hpow
      rintro _ ⟨b,c,hb,hc,hd,rfl⟩
      refine Submodule.subset_span ⟨b,c,hb,hc,hd,?_⟩
      rw [lift_deltaLeft, lift_deltaRight (F := F) (P.mono_mem _),
        Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, zpow_natCast]
      rfl }

end SkewFamily
end CatLib.HopfCohomology.Pointed

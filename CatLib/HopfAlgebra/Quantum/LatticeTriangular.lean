/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.HopfAlgebra.Quantum.LatticeDatum
public import CatLib.HopfAlgebra.Quantum.Triangular.Decomposition

/-!
# Triangular decomposition for quantum groups with arbitrary torus lattice

The compatibility equation of a lattice datum identifies the scalar twists of
its induced modules with the adjoint strings of the root presentation. This
gives an inverse to multiplication on the three subalgebras, without a finite
type condition or a genericity assumption on the admissible parameter.
-/
@[expose] public section
noncomputable section

namespace CatLib.QuantumGroup.LatticeDatum
open TensorProduct Triangular

section Scalars

variable {k : Type*} [Field k] (q : kˣ)

/-- A sum of differences of powers of `q` which cancels by reflecting the index. -/
theorem sum_zpow_sub_eq_zero (a b : ℤ) (n : ℕ) (h : 2 * a + ((n : ℤ) - 1) * b = 0) :
    ∑ s ∈ Finset.range n, (((q ^ a : kˣ) : k) * ((q ^ b : kˣ) : k) ^ s
      - ((q ^ (-a) : kˣ) : k) * ((q ^ (-b) : kˣ) : k) ^ s) = 0 := by
  have key : ∀ s ∈ Finset.range n, ((q ^ a : kˣ) : k) * ((q ^ b : kˣ) : k) ^ s
      = ((q ^ (-a) : kˣ) : k) * ((q ^ (-b) : kˣ) : k) ^ (n - 1 - s) := by
    intro s hs
    have hs' := Finset.mem_range.mp hs
    rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul,
      ← Units.val_mul, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add,
      ← zpow_add]
    congr 2
    have : ((n - 1 - s : ℕ) : ℤ) = (n : ℤ) - 1 - s := by omega
    rw [this]
    linear_combination h
  rw [Finset.sum_sub_distrib, sub_eq_zero, Finset.sum_congr rfl key]
  exact Finset.sum_range_reflect (fun s => ((q ^ (-a) : kˣ) : k) * ((q ^ (-b) : kˣ) : k) ^ s) n

/-- A product of factors `1 - q ^ (a + s * b + c)` vanishes when one of the exponents is
zero. -/
theorem prod_one_sub_zpow_eq_zero (a b c : ℤ) {n s₀ : ℕ} (hs : s₀ < n)
    (h : a + s₀ * b + c = 0) :
    ∏ s ∈ Finset.range n,
      (1 - ((q ^ a : kˣ) : k) * ((q ^ b : kˣ) : k) ^ s * ((q ^ c : kˣ) : k)) = 0 := by
  refine Finset.prod_eq_zero (Finset.mem_range.mpr hs) ?_
  rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← Units.val_mul, ← zpow_natCast, ← zpow_mul,
    ← zpow_add, ← zpow_add]
  have : a + b * s₀ + c = 0 := by linear_combination h
  rw [this, zpow_zero, Units.val_one, sub_self]

end Scalars

variable {I Λ k : Type*} [Field k] [AddCommGroup Λ] {D : Datum k I} (L : LatticeDatum D Λ)

/-- Positive generators inside the lattice algebra. -/
abbrev raising (i : I) := L.ofRoot (E D i)

/-- Negative generators inside the lattice algebra. -/
abbrev lowering (i : I) := L.ofRoot (F D i)

theorem weight_root (i j : I) : weight D.q (L.pairing j (L.root i)) = D.w i j := by
  rw [L.compatible, Datum.w, Datum.param, weight, weight, zpow_mul, zpow_natCast]

/-- The lattice characters satisfy the cancellation identities for
the induced action. -/
def serreDatum : SerreDatum k I Λ where
  χ i μ := weight D.q (L.pairing i μ)
  χ_zero i := by rw [weight, map_zero, zpow_zero, Units.val_one]
  χ_add i μ ν := by simp only [weight, map_add, zpow_add, Units.val_mul]
  α := L.root
  c := D.coeff
  n := D.serreExp
  sum_eq_zero i j hij := by
    simp only [weight, map_neg]
    refine sum_zpow_sub_eq_zero D.q _ _ _ ?_
    rw [L.compatible, L.compatible, D.diag, D.serreExp_eq hij]
    push_cast
    linear_combination -(2 * (D.d i : ℤ)) * D.neg_mult hij
  prod_eq_zero i j hij := by
    refine prod_one_sub_zpow_eq_zero D.q _ _ _ (s₀ := D.mult i j)
      (by rw [D.serreExp_eq hij]; omega) ?_
    rw [L.compatible, L.compatible, L.compatible, D.diag, ← D.symm i j]
    linear_combination -(2 * (D.d i : ℤ)) * D.neg_mult hij
  prod_eq_zero' i j hij := by
    refine prod_one_sub_zpow_eq_zero D.q _ _ _ (s₀ := 0)
      (by rw [D.serreExp_eq hij]; omega) ?_
    rw [map_neg, L.compatible, L.compatible, L.compatible, ← D.symm i j]
    push_cast
    ring

theorem serreDatum_serre {A : Type*} [Ring A] [Algebra k A] {i j : I} (hij : i ≠ j) (x z : A) :
    L.serreDatum.serre i j x z = serre (D.param i) (D.mult i j) x z := by
  change bracketList x (geometricTwists (weight D.q (L.pairing j (L.root i)))
    (weight D.q (L.pairing i (L.root i))) (D.serreExp i j)) z = _
  rw [L.weight_root, L.weight_root, Datum.w, Datum.w, D.diag, ← D.neg_mult hij, D.serreExp_eq hij]
  exact bracketList_eq_adString _ _ _ _ _

theorem chi_neg (μ : Λ) (i : I) : L.serreDatum.χ i (-μ) = (weight D.q (L.pairing i μ))⁻¹ := by
  simp [serreDatum, weight, zpow_neg]

/-- The lattice algebra is a representation of its Serre datum. -/
theorem isRep_generators : IsRep L.serreDatum L.raising L.lowering L.toral where
  g_zero := L.toral_zero
  g_add := L.toral_add
  g_e := L.toral_mul_E
  g_f μ i := by rw [L.chi_neg]; exact L.toral_mul_F μ i
  e_f i := by
    apply sub_eq_iff_eq_add'.mp
    simpa only [serreDatum, map_sub, map_mul, map_smul, ofRoot_K, ofRoot_Kinv] using
      congrArg L.ofRoot (commutator D i)
  e_f_ne i j h := by simpa only [map_mul] using congrArg L.ofRoot (E_mul_F D h)
  serre_e i j h := by
    rw [L.serreDatum_serre h, raising, raising, ← map_serre, serre_E _ h, map_zero]
  serre_f i j h := by
    rw [L.serreDatum_serre h, lowering, lowering, ← map_serre, serre_F _ h, map_zero]

theorem adjoin_generators :
    Algebra.adjoin k (Set.range L.raising ∪ Set.range L.lowering ∪ Set.range L.toral) = ⊤ := by
  refine eq_top_iff.mpr fun x _ => L.induction_on x (fun _ => Subalgebra.algebraMap_mem _ _)
    (fun μ => Algebra.subset_adjoin (Or.inr ⟨μ, rfl⟩))
    (fun i => Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, rfl⟩)))
    (fun i => Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩)))
    (fun _ _ => add_mem) (fun _ _ => mul_mem)

section Lift

variable {A : Type*} [Ring A] [Algebra k A] {e f : I → A} {g : Λ → A}
  (h : IsRep L.serreDatum e f g)

def rootImages (e f : I → A) (g : Λ → A) : Generator I → A
  | .K i => g (L.root i)
  | .Kinv i => g (-L.root i)
  | .E i => e i
  | .F i => f i

include h in
theorem rootRelations : Relations D (L.rootImages e f g) where
  inv_right i := by simp only [rootImages, ← h.g_add, add_neg_cancel, h.g_zero]
  inv_left i := by simp only [rootImages, ← h.g_add, neg_add_cancel, h.g_zero]
  torus i j := by simp only [rootImages, ← h.g_add, add_comm]
  pos i j := by rw [← L.weight_root]; exact h.g_e _ _
  neg i j := by rw [← L.weight_root, ← L.chi_neg]; exact h.g_f _ _
  comm i := sub_eq_iff_eq_add'.mpr (h.e_f i)
  cross := h.e_f_ne
  serreE i j hij := by rw [← L.serreDatum_serre hij]; exact h.serre_e _ _ hij
  serreF i j hij := by rw [← L.serreDatum_serre hij]; exact h.serre_f _ _ hij

/-- Extend a representation through the root presentation and the torus. -/
def liftOfIsRep : L.AlgebraOf →ₐ[k] A :=
  L.lift (QuantumGroup.lift D (L.rootImages e f g) (L.rootRelations h)) g {
    zero := h.g_zero
    add := h.g_add
    root := fun i => by rw [K, lift_gen]; rfl
    pos := fun μ i => by rw [E, lift_gen]; exact h.g_e μ i
    neg := fun μ i => by rw [F, lift_gen, ← L.chi_neg]; exact h.g_f μ i }

@[simp] theorem liftOfIsRep_E (i : I) : L.liftOfIsRep h (L.raising i) = e i := by
  rw [liftOfIsRep, raising, lift_ofRoot, E, lift_gen]; rfl

@[simp] theorem liftOfIsRep_F (i : I) : L.liftOfIsRep h (L.lowering i) = f i := by
  rw [liftOfIsRep, lowering, lift_ofRoot, F, lift_gen]; rfl

@[simp] theorem liftOfIsRep_K (μ : Λ) : L.liftOfIsRep h (L.toral μ) = g μ :=
  L.lift_toral _ _ _ _

end Lift

/-- The generator `F i` as an element of the negative part. -/
def negGen (i : I) : Algebra.adjoin k (Set.range L.lowering) :=
  ⟨L.lowering i, Algebra.subset_adjoin ⟨i, rfl⟩⟩

/-- The generator `K μ` as an element of the Cartan part. -/
def cartanGen (μ : Λ) : Algebra.adjoin k (Set.range L.toral) :=
  ⟨L.toral μ, Algebra.subset_adjoin ⟨μ, rfl⟩⟩

/-- The generator `E i` as an element of the positive part. -/
def posGen (i : I) : Algebra.adjoin k (Set.range L.raising) :=
  ⟨L.raising i, Algebra.subset_adjoin ⟨i, rfl⟩⟩

/-- A family generating a subalgebra generates it from inside. -/
theorem adjoin_range_subtype_eq_top {A ι : Type*} [Ring A] [Algebra k A] (f : ι → A)
    (g : ι → Algebra.adjoin k (Set.range f)) (hg : ∀ i, (g i : A) = f i) :
    Algebra.adjoin k (Set.range g) = ⊤ := by
  have : Set.range g = ((↑) ⁻¹' Set.range f : Set (Algebra.adjoin k (Set.range f))) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i, (hg i).symm⟩
    · rintro ⟨i, hi⟩
      exact ⟨i, Subtype.ext ((hg i).trans hi)⟩
  rw [this]
  exact Algebra.adjoin_adjoin_coe_preimage

/-- The negative part is generated by the `F i`. -/
theorem adjoin_range_negGen : Algebra.adjoin k (Set.range (negGen L)) = ⊤ :=
  adjoin_range_subtype_eq_top (L.lowering) (negGen L) fun _ => rfl

/-- The Cartan part is generated by the `K μ`. -/
theorem adjoin_range_cartanGen : Algebra.adjoin k (Set.range (cartanGen L)) = ⊤ :=
  adjoin_range_subtype_eq_top (L.toral) (cartanGen L) fun _ => rfl

/-- The positive part is generated by the `E i`. -/
theorem adjoin_range_posGen : Algebra.adjoin k (Set.range (posGen L)) = ⊤ :=
  adjoin_range_subtype_eq_top (L.raising) (posGen L) fun _ => rfl

/-- `K 0 = 1` in the Cartan part. -/
theorem cartanGen_zero : cartanGen L 0 = 1 :=
  Subtype.ext L.toral_zero

/-- `K (μ + ν) = K μ * K ν` in the Cartan part. -/
theorem cartanGen_add (μ ν : Λ) :
    cartanGen L (μ + ν) = cartanGen L μ * cartanGen L ν :=
  Subtype.ext (L.toral_add μ ν)

/-- The Serre relations hold in the negative part. -/
theorem serre_negGen {i j : I} (hij : i ≠ j) :
    (serreDatum L).serre i j (negGen L i) (negGen L j) = 0 := by
  apply Subtype.val_injective
  have h := map_bracketList (Algebra.adjoin k (Set.range L.lowering)).val (negGen L i) (negGen L j)
    (geometricTwists ((serreDatum L).χ j ((serreDatum L).α i))
      ((serreDatum L).χ i ((serreDatum L).α i)) ((serreDatum L).n i j))
  exact h.trans (L.isRep_generators.serre_f i j hij)

/-- The Serre relations hold in the positive part. -/
theorem serre_posGen {i j : I} (hij : i ≠ j) :
    (serreDatum L).serre i j (posGen L i) (posGen L j) = 0 := by
  apply Subtype.val_injective
  have h := map_bracketList (Algebra.adjoin k (Set.range L.raising)).val (posGen L i) (posGen L j)
    (geometricTwists ((serreDatum L).χ j ((serreDatum L).α i))
      ((serreDatum L).χ i ((serreDatum L).α i)) ((serreDatum L).n i j))
  exact h.trans (L.isRep_generators.serre_e i j hij)

/-- The action of `U_q(𝔤)` on the module `TriMod` built from the positive part: `E i`,
`F i`, `K μ` act by the operators `indE`, `indF`, `indK`. -/
def triRep [DecidableEq I] :
    L.AlgebraOf →ₐ[k]
      Module.End k (TriMod (serreDatum L) (Algebra.adjoin k (Set.range L.raising))) :=
  L.liftOfIsRep (isRep_triMod (serreDatum L) (posGen L) fun _ _ hij => L.serre_posGen hij)

/-- **Triangular decomposition of `U_q(𝔤)`.**  For every field `k`, admissible unit `q` and lattice
datum `L`, there is a linear isomorphism `U⁻ ⊗ U⁰ ⊗ U⁺ ≃ U_q(𝔤)` sending `x ⊗ y ⊗ z` to the product
`x * y * z`; here `U⁻`, `U⁰`, `U⁺` are the subalgebras generated by the `F i`, the `K μ` and
the `E i`. -/
theorem exists_triangular_equiv :
    ∃ φ : (Algebra.adjoin k (Set.range L.lowering) ⊗[k]
        Algebra.adjoin k (Set.range L.toral)) ⊗[k]
        Algebra.adjoin k (Set.range L.raising) ≃ₗ[k] L.AlgebraOf,
      ∀ x y z, φ ((x ⊗ₜ[k] y) ⊗ₜ[k] z) = (x : L.AlgebraOf) * y * z := by
  classical
  obtain ⟨φ, hφ⟩ := exists_equiv_of_rep (serreDatum L)
    (Algebra.adjoin k (Set.range L.lowering)).val (Algebra.adjoin k (Set.range L.toral)).val
    (Algebra.adjoin k (Set.range L.raising)).val
    (fA := negGen L) (gA := cartanGen L) (eA := posGen L)
    (E := L.raising) (F := L.lowering) (K := L.toral)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    L.isRep_generators.toIsPreRep L.adjoin_generators
    (adjoin_range_negGen L) (adjoin_range_cartanGen L) (adjoin_range_posGen L)
    (fun _ _ hij => L.serre_negGen hij) (cartanGen_zero L) (cartanGen_add L)
    (triRep L) (fun i => L.liftOfIsRep_E _ i) (fun i => L.liftOfIsRep_F _ i)
    (fun μ => L.liftOfIsRep_K _ μ)
  exact ⟨φ, hφ⟩

/-- Multiplication in negative, toral, positive order as a linear equivalence. -/
def triangularEquiv :
    (Algebra.adjoin k (Set.range L.lowering) ⊗[k]
      Algebra.adjoin k (Set.range L.toral)) ⊗[k]
      Algebra.adjoin k (Set.range L.raising) ≃ₗ[k] L.AlgebraOf :=
  L.exists_triangular_equiv.choose

@[simp] theorem triangularEquiv_tmul
    (x : Algebra.adjoin k (Set.range L.lowering))
    (y : Algebra.adjoin k (Set.range L.toral))
    (z : Algebra.adjoin k (Set.range L.raising)) :
    L.triangularEquiv ((x ⊗ₜ[k] y) ⊗ₜ[k] z) = (x : L.AlgebraOf) * y * z :=
  L.exists_triangular_equiv.choose_spec x y z

end CatLib.QuantumGroup.LatticeDatum

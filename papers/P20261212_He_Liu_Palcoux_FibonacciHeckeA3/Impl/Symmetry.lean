/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Profiles
public import CatLib.FusionRing.Table.PositiveCharacter
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Actions.Regular
public import CatLib.FusionCategory.Grothendieck.EquivalentTables

/-! # Diagram symmetry on the Grothendieck ring (Theorem 6.3)

The three simples of dimension `φ` recover the generating path. Its only
nontrivial symmetry reverses the endpoints. Associativity propagates
this symmetry from the generators to the whole based ring.
-/

@[expose] public section
namespace CatLib.MoritaClassification
open CategoryTheory
open scoped goldenRatio
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 240000
set_option maxRecDepth 4096

namespace Actions

def reverseLabels : Fin 24 → Fin 24 :=
  ![0,3,2,1,8,5,7,6,4,13,14,11,12,9,10,19,17,16,18,15,22,21,20,23]

/-- The endpoint exchange on simple classes, in the reduced-word order. -/
def sigma : Equiv.Perm (Fin 24) where
  toFun := reverseLabels
  invFun := reverseLabels
  left_inv := by intro i; revert i; decide +kernel
  right_inv := by intro i; revert i; decide +kernel

def rev : Color → Color := ![s₃,s₂,s₁]

theorem sigma_generator : ∀ c, sigma (generator c) = generator (rev c) := by decide +kernel

theorem sigma_step : ∀ c i j, rank24.N c i j = rank24.N (rev c) (sigma i) (sigma j) := by
  decide +kernel

/-- Removing a final generator gives a lower label and a simple product. -/
theorem predecessor : ∀ i : Fin 24, i ≠ 0 → ∃ u < i, ∃ c : Color,
    (word i).length = (word u).length + 1 ∧ ∀ j, rank24.N c u j = if j = i then 1 else 0 := by decide +kernel

variable {T : FusionTable 24} (rule : ∀ v c j, T v (generator c) j = rank24.N c v j)

include rule in
/-- The right multiplication table alone forces all 24 simple dimensions. -/
theorem hecke_fpDim {d} (laws : T.Laws 0 d) (v : Fin 24) :
    T.fpDim v = φ ^ (word v).length := by
  have chi := laws.fpDim_dimensionCharacter
  have one : T.fpDim 0 = 1 := by
    have h := chi.map_mul 0 0
    simp [laws.rightUnit] at h
    exact mul_left_cancel₀ (chi.positive 0).ne' (by simpa using h)
  have gen (c : Color) : T.fpDim (generator c) = φ := by
    have sq : ∀ c j, rank24.N c (generator c) j =
        (if j = 0 then 1 else 0) + (if j = generator c then 1 else 0) := by decide +kernel
    have h := chi.map_mul (generator c) (generator c)
    simp only [rule, sq, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
      add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, one] at h
    have a : 1 < T.fpDim (generator c) := by nlinarith [chi.positive (generator c)]
    have b : 1 < φ := by nlinarith [Real.goldenRatio_sq, Real.goldenRatio_pos]
    nlinarith [Real.goldenRatio_sq, mul_pos (sub_pos.mpr a) (sub_pos.mpr b)]
  induction v using WellFoundedLT.induction with
  | ind v ih =>
    by_cases hv : v = 0
    · rw [hv, one, show (word 0).length = 0 from rfl, pow_zero]
    obtain ⟨u, lt, c, len, step⟩ := predecessor v hv
    have h := chi.map_mul u (generator c)
    simp only [rule, step, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
    rw [← h, gen, ih u lt, len, pow_succ]

variable {C : Type*} [Category* C]

/-- Dimension calculation for any fusion category with the Hecke rules. -/
theorem hecke_dimensions (k : Type*) [Field k] [IsAlgClosed k] [FusionCategory k C]
    (e : Fin 24 ≃ SimpleClass C) (unit : e 0 = fusionUnitClass k)
    (fusion : ∀ v c j, categoryTable k e v (generator c) j = rank24.N c v j) (i : Fin 24) :
    fusionFPDim k (e i).rep = φ ^ (word i).length := by
  let := SimpleClass.fintype k C
  have laws := categoryTable_laws k e
  rw [← unit, Equiv.symm_apply_apply] at laws
  rw [← categoryTable_fpDim k e]
  exact hecke_fpDim fusion laws i

include rule in
/-- The generator rule extends to a based automorphism of the whole table. -/
theorem sigma_preserves {d} (laws : T.Laws 0 d) (v w j : Fin 24) :
    T (sigma v) (sigma w) (sigma j) = T v w j := by
  induction w using WellFoundedLT.induction generalizing j with
  | ind w ih =>
    by_cases hw : w = 0
    · rw [hw, show sigma 0 = 0 from rfl, laws.rightUnit, laws.rightUnit]
      simp only [sigma.injective.eq_iff]
    obtain ⟨u, lt, c, _, step⟩ := predecessor w hw
    have a := laws.assoc v u (generator c) j
    simp only [rule, step, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true] at a
    have b := laws.assoc (sigma v) (sigma u) (generator (rev c)) (sigma j)
    rw [← Equiv.sum_comp sigma (fun i => T (sigma v) (sigma u) i * T i (generator (rev c)) (sigma j)),
      ← Equiv.sum_comp sigma (fun i => T (sigma u) (generator (rev c)) i * T (sigma v) i (sigma j))] at b
    simp only [rule, ← sigma_step, ih u lt, step, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at b
    exact b.symm.trans a

include rule in
private theorem recover_mate {g : Equiv.Perm (Fin 24)}
    (hg : ∀ i j k, T i j k = T (g i) (g j) (g k))
    {c c' : Color} (h : g (generator c) = generator c') (i : Fin 24) :
    g (rank24.mate c i) = rank24.mate c' (g i) := by
  have ne : rank24.mate c i ≠ i := (show ∀ c i, rank24.mate c i ≠ i by decide +kernel) c i
  have a := hg i (generator c) (rank24.mate c i)
  rw [h, rule, rule] at a
  by_contra bad
  simp [Triple.N, Ne.symm ne, Ne.symm bad] at a

include rule in
private theorem generator_images {g : Equiv.Perm (Fin 24)}
    (dims : ∀ i, T.fpDim i = Row.r24.dim i) (hg : ∀ i j k, T i j k = T (g i) (g j) (g k)) :
    g 0 = 0 ∧ ((∀ c, g (generator c) = generator c) ∨
      (∀ c, g (generator c) = generator (rev c))) := by
  have coeffs (i) : Row.r24.a i = Row.r24.a (g i) ∧ Row.r24.b i = Row.r24.b (g i) :=
    GoldenRatio.coeff_nat ((dims i).symm.trans ((FusionTable.fpDim_relabel g hg i).trans (dims _)))
  have gen (c : Color) : ∃ t : Color, g (generator c) = generator t :=
    (show ∀ (c : Color) (i : Fin 24), Row.r24.a (generator c) = Row.r24.a i ∧
      Row.r24.b (generator c) = Row.r24.b i → ∃ t : Color, i = generator t by
        decide +kernel) c _ (coeffs _)
  refine ⟨(show ∀ i : Fin 24, Row.r24.a (0 : Fin 24) = Row.r24.a i ∧
    Row.r24.b (0 : Fin 24) = Row.r24.b i → i = 0 by decide +kernel) _ (coeffs _), ?_⟩
  obtain ⟨a, ha⟩ := gen s₁
  obtain ⟨b, hb⟩ := gen s₂
  obtain ⟨c, hc⟩ := gen s₃
  have ne {u v a b : Color} (hu : g (generator u) = generator a)
      (hv : g (generator v) = generator b) (hn : generator u ≠ generator v) :
      generator a ≠ generator b :=
    fun e => hn (g.injective (hu.trans (e.trans hv.symm)))
  have ab := ne ha hb (by decide +kernel)
  have ac := ne ha hc (by decide +kernel)
  have bc := ne hb hc (by decide +kernel)
  have comm : rank24.mate c (generator a) = rank24.mate a (generator c) := by
    have h₁ := (recover_mate rule hg hc (generator s₁)).trans (congrArg (rank24.mate c) ha)
    have h₂ := (recover_mate rule hg ha (generator s₃)).trans (congrArg (rank24.mate a) hc)
    have eq : rank24.mate s₃ (generator s₁) = rank24.mate s₁ (generator s₃) := by decide +kernel
    exact h₁.symm.trans ((congrArg g eq).trans h₂)
  have perms : ∀ a b c, generator a ≠ generator b → generator a ≠ generator c →
      generator b ≠ generator c → rank24.mate c (generator a) = rank24.mate a (generator c) →
      (a = s₁ ∧ b = s₂ ∧ c = s₃) ∨ (a = s₃ ∧ b = s₂ ∧ c = s₁) := by decide +kernel
  rcases perms a b c ab ac bc comm with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · left; intro i; fin_cases i
    · exact ha
    · exact hb
    · exact hc
  · right; intro i; fin_cases i
    · exact ha
    · exact hb
    · exact hc

include rule in
/-- At the based-ring level the automorphisms are exactly the identity
and endpoint exchange. -/
theorem based_automorphism_iff {d} (laws : T.Laws 0 d)
    (g : Equiv.Perm (Fin 24)) :
    (∀ i j k, T i j k = T (g i) (g j) (g k)) ↔ g = 1 ∨ g = sigma := by
  constructor
  · intro hg
    have dims (i) := (hecke_fpDim rule laws i).trans (Row.hecke_dim i).symm
    obtain ⟨z, imgs⟩ := generator_images rule dims hg
    have unique (f : Equiv.Perm (Fin 24)) (fz : f 0 = 0)
        (hf : ∀ i j k, T i j k = T (f i) (f j) (f k))
        (gen : ∀ c, g (generator c) = f (generator c)) : g = f := by
      apply Equiv.ext
      intro i
      induction i using WellFoundedLT.induction with
      | ind i ih =>
        by_cases hi : i = 0
        · rw [hi, z, fz]
        obtain ⟨u, lt, c, _, step⟩ := predecessor i hi
        have a := hg u (generator c) i
        let j := f.symm (g i)
        have b := hf u (generator c) j
        rw [ih u lt, gen, rule, step, ite_eq_left rfl] at a
        rw [rule, step, show f j = g i from f.apply_symm_apply _] at b
        have ji : j = i := by
          by_contra hj
          rw [ite_eq_right hj, ← a] at b
          exact zero_ne_one b
        exact (f.apply_symm_apply (g i)).symm.trans (congrArg f ji)
    rcases imgs with h | h
    · exact .inl (unique 1 rfl (fun _ _ _ => rfl) h)
    · exact .inr (unique sigma rfl (fun i j k => (sigma_preserves rule laws i j k).symm)
        fun c => (h c).trans (sigma_generator c).symm)
  · rintro (rfl | rfl)
    · exact fun _ _ _ => rfl
    · exact fun i j k => (sigma_preserves rule laws i j k).symm

/-- Any linear tensor autoequivalence fixes all simple classes or exchanges
the two endpoints. The theorem concerns the induced permutation only. -/
theorem tensor_symmetry (k : Type*) [Field k] [IsAlgClosed k] [FusionCategory k C]
    (e : Fin 24 ≃ SimpleClass C) (unit : e 0 = fusionUnitClass k)
    (fusion : ∀ v c j, categoryTable k e v (generator c) j = rank24.N c v j)
    (F : C ≌ C) [F.functor.Additive] [F.functor.Linear k] [F.functor.Monoidal] :
    let g := (e.trans (SimpleClass.equivOfEquivalence F)).trans e.symm
    g = 1 ∨ g = sigma := by
  let := SimpleClass.fintype k C
  have laws := categoryTable_laws k e
  rw [← unit, Equiv.symm_apply_apply] at laws
  apply (based_automorphism_iff fusion laws _).mp
  intro i j l
  have h := congrFun (congrFun (congrFun (categoryTable_of_equivalence (k := k) F e) i) j) l
  simpa only [categoryTable, Equiv.trans_apply, Equiv.apply_symm_apply] using h.symm

theorem sigma_ne_one : sigma ≠ 1 := by
  intro eq
  have h : sigma 1 = 1 := by rw [eq]; rfl
  exact (by decide +kernel : sigma 1 ≠ 1) h

end Actions
end CatLib.MoritaClassification

/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 01:58:57 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.AffinePoints
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.Algebra.Polynomial.OfFn

/-! # The affine chart of colored configurations

One monic polynomial encodes each color, using its coefficients below
the leading term. Removing the resultant of the product with its
derivative says exactly that the product is separable. In particular
the chart includes nonsplit configurations over finite extensions.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.ColoredCoordinates
open Polynomial
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {I : Type*} {n : ℕ} (w : Fin n → I)
  {R k K : Type} [CommRing R] [Field k] [Field K] [Algebra k K]

abbrev Color := Quotient (Setoid.ker w)

noncomputable instance colors : Fintype (Color w) := Fintype.ofFinite _

def label : Fin n → Color w := Quotient.mk _

theorem label_eq (i j) : label w i = label w j ↔ w i = w j :=
  Quotient.eq

def slots (b : Color w) : Finset (Fin n) := Finset.univ.filter (fun i => label w i = b)

abbrev Coord := (b : Color w) × Fin (slots w b).card

theorem total : (∑ b, (slots w b).card) = n := by
  unfold slots
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  simp

theorem card : Fintype.card (Coord w) = n := by
  simp only [Coord,Fintype.card_sigma,Fintype.card_fin,total]

def block (x : Coord w → R) (b : Color w) : R[X] :=
  X ^ (slots w b).card + ofFn _ (fun i => x ⟨b,i⟩)

theorem block_monic (x : Coord w → R) (b : Color w) : (block w x b).Monic :=
  monic_X_pow_add (ofFn_degree_lt _)

theorem block_degree [Nontrivial R] (x : Coord w → R) (b : Color w) :
    (block w x b).natDegree = (slots w b).card := by
  apply natDegree_eq_of_degree_eq_some
  rw [block,degree_add_eq_left_of_degree_lt,degree_X_pow]
  rw [degree_X_pow]
  exact ofFn_degree_lt _

theorem block_map {S : Type} [CommRing S] (x : Coord w → R) (b : Color w) (u : R →+* S) :
    (block w x b).map u = block w (fun i => u (x i)) b := by
  simp [block,ofFn_eq_sum_monomial,Polynomial.map_sum]

def product (x : Coord w → R) := ∏ b, block w x b

theorem product_monic (x : Coord w → R) : (product w x).Monic :=
  monic_prod_of_monic _ _ (fun b _ => block_monic w x b)

theorem product_degree [Nontrivial R] (x : Coord w → R) : (product w x).natDegree = n := by
  unfold product
  rw [natDegree_prod_of_monic _ _ (fun b _ => block_monic w x b)]
  simp only [block_degree,total]

theorem product_map {S : Type} [CommRing S] (x : Coord w → R) (u : R →+* S) :
    (product w x).map u = product w (fun i => u (x i)) := by
  simp only [product,Polynomial.map_prod,block_map]

def divisor (k : Type) [Field k] : MvPolynomial (Coord w) k :=
  let f := product w (MvPolynomial.X (R := k))
  resultant f (derivative f) n (n-1)

theorem evaluate (x : Coord w → K) :
    MvPolynomial.aeval x (divisor w k) = resultant (product w x) (derivative (product w x)) := by
  let u := (MvPolynomial.aeval x (R := k)).toRingHom
  let f := product w (MvPolynomial.X (R := k))
  have m : f.map u = product w x := by
    unfold f
    rw [product_map]
    simp [u]
  change u (resultant f (derivative f) n (n-1)) = _
  rw [← resultant_map_map,← derivative_map,m]
  have le := natDegree_derivative_le (product w x)
  rw [product_degree] at le
  conv_lhs =>
    arg 4
    rw [← Nat.add_sub_of_le le]
  have mon := (product_monic w x).coeff_natDegree
  rw [product_degree] at mon
  rw [resultant_add_right_deg _ _ _ _ _ le_rfl,mon,one_pow,one_mul,product_degree]

theorem mem (x : Coord w → K) : MvPolynomial.aeval x (divisor w k) ≠ 0 ↔
    (product w x).Separable := by
  rw [evaluate,← isUnit_iff_ne_zero,isUnit_resultant_iff_isCoprime (product_monic w x)]
  rfl

/-- Coefficients below the leading term determine a monic block. -/
theorem block_coeff (x : Coord w → R) (b : Color w) (i : Fin (slots w b).card) :
    (block w x b).coeff i.val = x ⟨b,i⟩ := by
  rw [block,coeff_add,ofFn_coeff_eq_val_of_lt _ i.isLt,coeff_X_pow,ite_eq_right i.isLt.ne,zero_add]

theorem ext {x y : Coord w → R} (eq : ∀ b, block w x b = block w y b) : x = y := by
  funext ⟨b,i⟩
  rw [← block_coeff w x b i,eq,block_coeff]

def rootsOf (z : Fin n → R) (b : Color w) := ∏ i ∈ slots w b, (X - C (z i))

def encode (z : Fin n → R) (i : Coord w) := (rootsOf w z i.1).coeff i.2.val

theorem block_of_coeff (x : Coord w → R) (b : Color w) (p : R[X])
    (mon : p.Monic) (d : p.natDegree = (slots w b).card)
    (coeffs : ∀ i, x ⟨b,i⟩ = p.coeff i.val) [Nontrivial R] : block w x b = p := by
  apply Polynomial.ext
  intro i
  rcases lt_trichotomy i (slots w b).card with h|rfl|h
  · exact (block_coeff w x b ⟨i,h⟩).trans (coeffs _)
  · have a := (block_monic w x b).coeff_natDegree
    have c := mon.coeff_natDegree
    rw [block_degree] at a
    rw [d] at c
    exact a.trans c.symm
  rw [coeff_eq_zero_of_natDegree_lt (by rwa [block_degree]),
    coeff_eq_zero_of_natDegree_lt (by rwa [d])]

theorem block_encode [Nontrivial R] (z : Fin n → R) (b : Color w) :
    block w (encode w z) b = rootsOf w z b := by
  apply block_of_coeff w _ _ _ (monic_prod_X_sub_C z _) _ (fun _ => rfl)
  rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
  simp

theorem monochrome [Nontrivial R] (hn : 0 < n) (same : ∀ i j, w i = w j)
    (p : R[X]) (mon : p.Monic) (d : p.natDegree = n) : ∃ x, product w x = p := by
  let b := label w ⟨0,hn⟩
  have one (u : Color w) : u = b := by
    obtain ⟨i,rfl⟩ := Quotient.exists_rep u
    exact (label_eq w _ _).mpr (same _ _)
  have all : slots w b = Finset.univ :=
    Finset.filter_true_of_mem (fun i _ => one (label w i))
  let x : Coord w → R := fun i => p.coeff i.2.val
  refine ⟨x,?_⟩
  rw [product,Finset.prod_eq_single b]
  · exact block_of_coeff w x b p mon (by simp [all,d]) fun _ => rfl
  · exact fun u _ ne => (ne (one u)).elim
  simp

theorem product_encode [Nontrivial R] (z : Fin n → R) :
    product w (encode w z) = ∏ i, (X - C (z i)) := by
  simp only [product,block_encode,rootsOf,slots]
  exact Finset.prod_fiberwise _ (label w) _

theorem distinct (z : Fin n → K) :
    MvPolynomial.aeval (encode w z) (divisor w k) ≠ 0 ↔ Function.Injective z := by
  rw [mem,product_encode,separable_prod_X_sub_C_iff]

theorem permute (z : Fin n → K) (σ : Equiv.Perm (Fin n)) (h : w ∘ σ = w) :
    encode w (z ∘ σ) = encode w z := by
  apply ext
  intro b
  rw [block_encode,block_encode]
  unfold rootsOf
  refine Finset.prod_equiv σ ?_ (fun _ _ => rfl)
  intro i
  have e : label w (σ i) = label w i := (label_eq w _ _).mpr (congrFun h i)
  simp [slots,e]

theorem orbit {x y : Fin n → K} (hy : Function.Injective y) :
    encode w x = encode w y ↔ ∃ σ : Equiv.Perm (Fin n), w ∘ σ = w ∧ x ∘ σ = y := by
  constructor
  · intro eq
    have r (i : Fin n) : ∃ j, w j = w i ∧ x j = y i := by
      have e : rootsOf w x (label w i) = rootsOf w y (label w i) := by
        rw [← block_encode,eq,block_encode]
      have a : eval (y i) (rootsOf w x (label w i)) = 0 := by
        rw [e,rootsOf,eval_prod]
        exact Finset.prod_eq_zero (show i ∈ slots w (label w i) by simp [slots]) (by simp)
      rw [rootsOf,eval_prod,Finset.prod_eq_zero_iff] at a
      obtain ⟨j,m,h⟩ := a
      refine ⟨j,(label_eq w _ _).mp (Finset.mem_filter.mp m).2,?_⟩
      simpa [sub_eq_zero,eq_comm] using h
    choose s c a using r
    have inj : Function.Injective s := by
      intro i j h
      apply hy
      rw [← a,← a,h]
    exact ⟨Equiv.ofBijective s (⟨inj,Finite.surjective_of_injective inj⟩),funext c,funext a⟩
  rintro ⟨σ,h,rfl⟩
  exact (permute w x σ h).symm

theorem nonempty [Finite k] (h : n ≤ Nat.card k) :
    ∃ z : Coord w → k, MvPolynomial.aeval z (divisor w k) ≠ 0 := by
  let := Fintype.ofFinite k
  obtain ⟨x⟩ := Function.Embedding.nonempty_of_card_le (α := Fin n) (β := k) (by simpa using h)
  exact ⟨_,(distinct w x).mpr x.injective⟩

theorem has_point [Finite k] {t : ℕ} [Fact t.Prime] [CharP k t] (h : n ≤ Nat.card k) :
    ∃ d : ℕ+, Nonempty (Affine.Point (divisor w k) t d) := by
  obtain ⟨z,hz⟩ := nonempty w h
  exact ⟨1,Affine.from_base z hz 1⟩

theorem encode_map {S : Type} [CommRing S] [Nontrivial R] [Nontrivial S]
    (z : Fin n → R) (f : R →+* S) :
    encode w (f ∘ z) = f ∘ encode w z := by
  apply ext
  intro b
  simp only [Function.comp_def]
  rw [block_encode,← block_map w (encode w z) b f,block_encode]
  simp [rootsOf,Polynomial.map_prod]

theorem lift_of_splits {x : Coord w → K} (h : (product w x).Separable)
    (split : ∀ b, (block w x b).Splits) :
    ∃ z : Fin n → K, Function.Injective z ∧ encode w z = x := by
  let roots (b) := (block w x b).roots.toFinset
  have nd (b) : (block w x b).roots.Nodup :=
    nodup_roots (h.of_dvd (Finset.dvd_prod_of_mem _ (Finset.mem_univ b)))
  have size (b) : Fintype.card (slots w b) = Fintype.card (roots b) := by
    unfold roots
    rw [Fintype.card_coe,Fintype.card_coe,Multiset.toFinset_card_of_nodup (nd _),
      ← (split b).natDegree_eq_card_roots,block_degree]
  let e (b) := Fintype.equivOfCardEq (size b)
  let z (i) := (e (label w i) ⟨i,by simp [slots]⟩).val
  have ze (b) (i) (hi : i ∈ slots w b) : z i = (e b ⟨i,hi⟩).val := by
    obtain rfl := (Finset.mem_filter.mp hi).2
    rfl
  have a : encode w z = x := by
    apply ext
    intro b
    rw [block_encode,rootsOf]
    have c : (∏ i ∈ slots w b, (X - C (z i))) = ∏ u ∈ roots b, (X - C u) := by
      rw [← Finset.prod_coe_sort,← Finset.prod_coe_sort (roots b)]
      exact Fintype.prod_equiv (e b) _ _ fun i => by rw [ze b i i.property]
    rw [c]
    refine Eq.trans ?_ ((split b).eq_prod_roots_of_monic (block_monic w x b)).symm
    change ((roots b).val.map _).prod = _
    rw [show (roots b).val = (block w x b).roots from
      (Multiset.toFinset_val _).trans (Multiset.dedup_eq_self.mpr (nd b))]
  refine ⟨z,separable_prod_X_sub_C_iff.mp ?_,a⟩
  rw [← product_encode w z,a]
  exact h

theorem geometric [IsAlgClosed K] (x : Coord w → K) :
    MvPolynomial.aeval x (divisor w k) ≠ 0 ↔
      ∃ z : Fin n → K, Function.Injective z ∧ encode w z = x := by
  constructor
  · exact fun h => lift_of_splits w ((mem w x).mp h) (fun _ => IsAlgClosed.splits _)
  rintro ⟨z,h,rfl⟩
  exact (distinct w z).mpr h

end CatLib.Frobenius.External.Companion.ColoredCoordinates

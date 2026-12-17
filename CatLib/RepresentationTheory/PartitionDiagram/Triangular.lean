/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:59:21 +08:00
-/
module

public import CatLib.RepresentationTheory.PartitionDiagram.LeadingTerm

/-! # Triangular decomposition by the size of a partition

Evaluate any additive invariant of a Young summand using the labels of
smaller size and its unique leading label. The coefficients are dimensions
of morphism spaces. Applying the same identity to the Hom pairing shows
that the coefficients are independent of the stable parameter.
-/

@[expose] public section
noncomputable section
namespace CatLib.PartitionDiagram
open CategoryTheory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {k : Type} [Field k] [CharZero k] {t : k} {d r s : ℕ}

theorem pairing_orthogonal (h : Stable t d) (p : Nat.Partition r) (q : Nat.Partition s)
    (a : r ≤ d) (b : s ≤ d) (ne : r ≠ s) :
    pairing (labeled t p) (labeled t q) = 0 := by
  apply pairing_zero
  intro f
  by_contra nz
  have := h.iso ((labeled_inRows t p).mono a) ((labeled_inRows t q).mono b)
    (labeled_indecomposable t p) (labeled_indecomposable t q) f nz
  exact ne (((labeled_shape t p).of_iso (asIso f)).size (labeled_shape t q))

theorem pairing_same_size (h : Stable t r) (p q : Nat.Partition r) :
    pairing (labeled t p) (labeled t q) = if p = q then 1 else 0 := by
  obtain ⟨a,ha⟩ := labeled_shape t p
  obtain ⟨b,hb⟩ := labeled_shape t q
  exact pairing_corner h (labeled_indecomposable t p) a b ha hb

/-- An invariant on the additive envelope. -/
structure AdditiveValue (t : k) where
  val : DeligneRep t → k
  zero : ∀ V, IsZero V → val V = 0
  iso : ∀ {V W}, (V ≅ W) → val V = val W
  split : ∀ {A B V} (a : Retract A V) (b : Retract B V),
    a.r ≫ a.i + b.r ≫ b.i = 𝟙 V → val V = val A + val B

def dimensionValue (t : k) : AdditiveValue t where
  val := dimension
  zero V z := by rw [dimension,(IsZero.iff_id_eq_zero _).mp z,map_zero]
  iso := dimension_iso
  split a b e := by
    rw [dimension,← e,map_add,envelopeTrace_cyclic a.r,envelopeTrace_cyclic b.r,
      a.retract,b.retract,dimension,dimension]

def pairingValue (W : DeligneRep t) : AdditiveValue t where
  val V := pairing V W
  zero _ z := pairing_zero (fun f => z.eq_of_src f 0)
  iso e := pairing_iso e (Iso.refl W)
  split := pairing_split

variable [IsAlgClosed k]

theorem AdditiveValue.expand (F : AdditiveValue t) (h : Stable t d)
    {V : DeligneRep t} (v : InRows d V) :
    F.val V = ∑ s ∈ Finset.range (d+1), ∑ q : Nat.Partition s,
      pairing (labeled t q) V * F.val (labeled t q) := by
  induction V using indecomposable_induction k (C := DeligneRep t) with
  | zero V z =>
    rw [F.zero V z]
    have e (U : DeligneRep t) : pairing U V = 0 := pairing_zero (fun f => z.eq_of_tgt f 0)
    simp only [e,zero_mul,Finset.sum_const_zero]
  | indec V i =>
    obtain ⟨r,p,u⟩ := shape_of_indecomposable i
    obtain ⟨e⟩ := iso_of_shape i (labeled_indecomposable t p) u (labeled_shape t p)
    have a := u.le v
    have w (U : DeligneRep t) : pairing U V = pairing U (labeled t p) :=
      pairing_iso (Iso.refl _) e
    simp only [F.iso e, w]
    rw [Finset.sum_eq_single_of_mem r (Finset.mem_range.mpr (Nat.lt_succ_of_le a))]
    · simp only [pairing_same_size (h.mono a), ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    · intro s hs ne
      apply Finset.sum_eq_zero
      intro q _
      rw [pairing_orthogonal h q p (Nat.le_of_lt_succ (Finset.mem_range.mp hs)) a ne,zero_mul]
  | sum V A B e ia ib =>
    obtain ⟨l,r,w⟩ := split_rows e
    rw [F.split l r w,ia (v.of_retract l),ib (v.of_retract r)]
    simp only [pairing_split_right l r w,add_mul,Finset.sum_add_distrib]

/-- The matrix relating Young summands to their simple constituents
has unit diagonal in order by partition size. -/
theorem AdditiveValue.triangular (F : AdditiveValue t) (h : Stable t r) (p : Nat.Partition r) :
    F.val (piece t p) = (∑ s ∈ Finset.range r, ∑ q : Nat.Partition s,
      pairing (labeled t q) (piece t p) * F.val (labeled t q)) + F.val (labeled t p) := by
  rw [F.expand h (piece_inRows t p), Finset.sum_range_succ]
  simp only [pairing_leading h, ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true]

end CatLib.PartitionDiagram

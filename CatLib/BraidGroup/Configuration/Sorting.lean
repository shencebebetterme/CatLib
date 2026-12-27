/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:18:54 +08:00
-/
module

public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Analysis.Complex.Basic
public import CatLib.BraidGroup.Garside.NormalForm

/-! # Chambers of unordered configurations in the plane

An unordered configuration is represented by its ordered list in lexicographic order.
Its topology is the quotient topology from all injective tuples. The local changes of
lexicographic order are measured by permutations whose lengths add along refinements.
-/

@[expose] public section

open Equiv Function Filter Topology CatLib.Garside.Perm

namespace CatLib.PlaneConfiguration

noncomputable section

variable {n : ℕ}

abbrev Ordered (n : ℕ) := {x : Fin n → ℂ // Injective x}

def key (z : ℂ) := toLex (z.re, z.im)

lemma key_injective : Injective key := by
  intro z w h
  have := toLex.injective h
  exact Complex.ext (congrArg Prod.fst this) (congrArg Prod.snd this)

@[ext] structure Unordered (n : ℕ) where
  val : Fin n → ℂ
  property : StrictMono (key ∘ val)

def sort (x : Ordered n) : Unordered n :=
  ⟨x.val ∘ Tuple.sort (key ∘ x.val), (Tuple.monotone_sort (key ∘ x.val)).strictMono_of_injective
    ((key_injective.comp x.property).comp (Equiv.injective _))⟩

instance : TopologicalSpace (Unordered n) :=
  TopologicalSpace.coinduced (sort (n := n)) inferInstance

lemma continuous_sort : Continuous (sort (n := n)) :=
  continuous_coinduced_rng

lemma sort_eq_iff {x : Ordered n} {y : Unordered n} :
    sort x = y ↔ ∃ p : Perm (Fin n), x.val = y.val ∘ p := by
  constructor
  · rintro rfl
    exact ⟨(Tuple.sort (key ∘ x.val))⁻¹, by funext i; simp [sort]⟩
  · rintro ⟨p,hp⟩
    have he : x.val ∘ (p⁻¹ : Perm (Fin n)) = y.val := by rw [hp]; funext i; simp
    have hm : Monotone ((key ∘ x.val) ∘ (p⁻¹ : Perm (Fin n))) := by rw [comp_assoc, he]; exact y.property.monotone
    apply Unordered.ext
    rw [← he]
    exact funext fun i => key_injective (congrFun (Tuple.unique_monotone (Tuple.monotone_sort _) hm) i)

lemma unordered_injective (x : Unordered n) : Injective x.val :=
  Injective.of_comp x.property.injective

def ordered (x : Unordered n) : Ordered n := ⟨x.val, unordered_injective x⟩

@[simp] lemma sort_ordered (x : Unordered n) : sort (ordered x) = x :=
  sort_eq_iff.mpr ⟨1, rfl⟩

/-- All strict comparisons, separately in the two coordinates, persist. -/
def Refines (x y : Fin n → ℂ) (p : Perm (Fin n)) : Prop :=
  (∀ i j, (x i).re < (x j).re → (y (p i)).re < (y (p j)).re) ∧
  (∀ i j, (x i).im < (x j).im → (y (p i)).im < (y (p j)).im)

variable {x y z : Fin n → ℂ} {p q : Perm (Fin n)}

lemma Refines.refl (x : Fin n → ℂ) : Refines x x 1 :=
  ⟨fun _ _ h => h, fun _ _ h => h⟩

lemma Refines.trans (h : Refines x y p) (k : Refines y z q) : Refines x z (q * p) :=
  ⟨fun i j l => k.1 _ _ (h.1 i j l), fun i j l => k.2 _ _ (h.2 i j l)⟩

private lemma sorted_coord (f g : Fin n → ℝ)
    (h : ∀ i j, f i < f j → g (p i) < g (p j)) :
    f ∘ ⇑(p⁻¹ * Tuple.sort g) = f ∘ Tuple.sort f := by
  refine Tuple.unique_monotone (fun i j l => le_of_not_gt fun e => ?_) (Tuple.monotone_sort _)
  have d := h _ _ e
  simp at d
  exact (Tuple.monotone_sort g l).not_gt d

lemma Refines.unique (h : Refines x y p) (k : Refines x y q) (hx : Injective x) : p = q := by
  have aux (f g : Fin n → ℝ) (h : ∀ i j, f i < f j → g (p i) < g (p j))
      (k : ∀ i j, f i < f j → g (q i) < g (q j)) (j : Fin n) : f (p⁻¹ j) = f (q⁻¹ j) := by
    obtain ⟨i,rfl⟩ := (Tuple.sort g).surjective j
    exact congrFun ((sorted_coord f g h).trans (sorted_coord f g k).symm) i
  apply inv_injective
  ext1 i
  exact hx (Complex.ext (aux (fun j => (x j).re) (fun j => (y j).re) h.1 k.1 i)
    (aux (fun j => (x j).im) (fun j => (y j).im) h.2 k.2 i))

lemma isOpen_refines (x : Fin n → ℂ) (p : Perm (Fin n)) :
    IsOpen {y : Ordered n | Refines x y.val p} := by
  simp only [Refines, Set.ofPred_and, Set.ofPred_forall]
  have ce (i : Fin n) : Continuous fun y : Ordered n => y.val (p i) :=
    (continuous_apply _).comp continuous_subtype_val
  apply IsOpen.inter
  · exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_iInter_of_finite fun _ => isOpen_lt
        (Complex.continuous_re.comp (ce i)) (Complex.continuous_re.comp (ce j))
  · exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_iInter_of_finite fun _ => isOpen_lt
        (Complex.continuous_im.comp (ce i)) (Complex.continuous_im.comp (ce j))

lemma eventually_refines (x : Unordered n) :
    ∀ᶠ y in 𝓝 x, ∃ p, Refines x.val y.val p := by
  have hopen : IsOpen {y : Unordered n | ∃ p, Refines x.val y.val p} := by
    rw [isOpen_coinduced]
    have he : (sort ⁻¹' {y : Unordered n | ∃ p, Refines x.val y.val p}) =
        ⋃ p, {z : Ordered n | Refines x.val z.val p} := by
      ext z
      obtain ⟨q,hq⟩ := sort_eq_iff.mp (rfl : sort z = sort z)
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_iUnion, hq]
      constructor
      · rintro ⟨p,hp⟩
        exact ⟨q⁻¹ * p, by simpa [Refines] using hp⟩
      · rintro ⟨p,hp⟩
        exact ⟨q * p, hp⟩
    rw [he]
    exact isOpen_iUnion fun p => isOpen_refines x.val p
  exact hopen.mem_nhds ⟨1, Refines.refl _⟩

lemma key_lt_iff {z w : ℂ} :
    key z < key w ↔ z.re < w.re ∨ z.re = w.re ∧ z.im < w.im :=
  Prod.Lex.lt_iff

lemma ordered_pair (x : Unordered n) {i j : Fin n} (h : i < j) :
    (x.val i).re < (x.val j).re ∨
      (x.val i).re = (x.val j).re ∧ (x.val i).im < (x.val j).im :=
  key_lt_iff.mp (x.property h)

lemma lt_of_re_lt {x : Unordered n} {i j : Fin n} (h : (x.val i).re < (x.val j).re) :
    i < j :=
  x.property.lt_iff_lt.mp (key_lt_iff.mpr (.inl h))

/-- A pair of strands cannot reverse twice under successive refinements. -/
lemma Refines.additive {x y z : Unordered n} (h : Refines x.val y.val p)
    (k : Refines y.val z.val q) : invCount (p⁻¹ * q⁻¹) = invCount p⁻¹ + invCount q⁻¹ := by
  have he : inversions p⁻¹ ∩ inversions q = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    rintro ⟨i,j⟩ hp
    rw [Finset.mem_inter, mem_inversions, mem_inversions] at hp
    rcases hp with ⟨⟨hij, hp⟩, _, hq⟩
    rcases ordered_pair x hp with h1 | ⟨_,h1⟩
    · have d := h.1 _ _ h1
      simp at d
      exact hij.not_ge (lt_of_re_lt d).le
    · have d := h.2 _ _ h1
      simp at d
      rcases ordered_pair y hij with h2 | ⟨_,h2⟩
      · exact hq.not_ge (lt_of_re_lt (k.1 _ _ h2)).le
      · exact d.not_ge h2.le
  simpa only [inv_inv, he, Finset.card_empty, mul_zero, add_zero] using invCount_mul_add p⁻¹ q⁻¹

end
end CatLib.PlaneConfiguration

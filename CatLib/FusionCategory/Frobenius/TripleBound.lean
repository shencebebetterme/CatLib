module

public import CatLib.FusionCategory.Frobenius.TripleGrowth
public import CatLib.FusionCategory.Frobenius.FourKernel

/-! # A rank bound from disjoint triples around the circle -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

variable {n r : ℕ} {S : Finset ℕ}
    {B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S)} [FiniteDimensional ℂ B]
    {β : cocycles₁ B} {x : S → B}
local notation "T" => bothEnds (S := S) n r
local notation "F" => delta (homogeneous β)
local notation "v" => (fun i => (x i,(1 : ℂ)))

local notation "K" => markKernel β

namespace WindowWitness
variable (w : WindowWitness B β x)
include w

theorem count_triples (size : 7 ≤ S.card) (t : ℕ → S)
    (inj : ∀ i j, i < S.card → j < S.card → t i = t j → i = j)
    (gap : ∀ k < S.card, CyclicGap (t k) (t (k+1))) (g : Gap (t 0) (t 1))
    (base : finrank ℂ (K {t 0,t 1,t 2,t 3}) + 4 ≤ finrank ℂ B + 1) :
    S.card + (S.card - 4) / 3 ≤ finrank ℂ B + 1 := by
  let P (k : ℕ) : Set S := {x | ∃ i < k, t i = x}
  have mem (k i : ℕ) (h : i < k) : t i ∈ P k := ⟨i,h,rfl⟩
  have out (k i : ℕ) (lo : k ≤ i) (hi : i < S.card) : t i ∉ P k := by
    rintro ⟨j,h,e⟩
    exact (Nat.ne_of_lt (lt_of_lt_of_le h lo)) (inj j i (by omega) hi e)
  have sub (j k : ℕ) (h : j ≤ k) : P j ⊆ P k := by
    rintro _ ⟨i,a,rfl⟩
    exact mem _ _ (lt_of_lt_of_le a h)
  have grow (k : ℕ) (lo : 4 ≤ k) (hi : k+3 ≤ S.card) :
      finrank ℂ (K (P (k+3))) + 4 ≤ finrank ℂ (K (P k)) := by
    have a := gap (k-1) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at a
    exact w.triple_step (by omega) (sub k (k+3) (by omega))
      g (mem _ _ (by omega)) (mem _ _ (by omega))
      a (gap k (by omega)) (gap (k+1) (by omega)) (gap (k+2) (by omega))
      (mem _ _ (by omega)) (mem _ _ (by omega)) (mem _ _ (by omega))
      (out _ _ (by omega) (by omega)) (out _ _ (by omega) (by omega)) (out _ _ (by omega) (by omega))
  have bound (k : ℕ) (lo : 4 ≤ k) (hi : k ≤ S.card) :
      finrank ℂ (K (P k)) + k + (k-4)/3 ≤ finrank ℂ B + 1 := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases e : k = 4
      · subst k
        have eq : P 4 = {t 0,t 1,t 2,t 3} := by
          ext x
          constructor
          · rintro ⟨i,h,rfl⟩
            interval_cases i <;> simp
          simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
          rintro (rfl|rfl|rfl|rfl) <;> exact mem _ _ (by decide)
        rw [eq]; exact base
      by_cases h : k < 7
      · have a := w.kernel_step (sub (k-1) k (by omega)) g
          (mem _ _ (by omega)) (mem _ _ (by omega)) (mem k (k-1) (by omega))
          (out _ _ le_rfl (by omega))
        have := ih (k-1) (by omega) (by omega) (by omega)
        omega
      have a := grow (k-3) (by omega) (by omega)
      rw [Nat.sub_add_cancel (by omega : 3 ≤ k)] at a
      have := ih (k-3) (by omega) (by omega) (by omega)
      omega
  have := bound S.card (by omega) le_rfl
  omega

/-- Four consecutive marks provide the initial codimension. Proceed
around the circle, counting four more dimensions per full triple. -/
theorem triple_bound (size : 7 ≤ S.card) :
    S.card + (S.card - 4) / 3 ≤ finrank ℂ B + 1 := by
  let g := S.orderIsoOfFin rfl
  let f (i : ℕ) := g ⟨i % S.card, Nat.mod_lt _ (by omega)⟩
  have val (i : ℕ) (h : i < S.card) : f i = g ⟨i,h⟩ := by simp [f,Nat.mod_eq_of_lt h]
  have step (i : ℕ) (h : i+1 < S.card) : Gap (f i) (f (i+1)) := by
    rw [val i (by omega),val _ h]
    refine ⟨g.strictMono (by simp [Fin.lt_def]),fun x => ?_⟩
    obtain ⟨k,rfl⟩ := g.surjective x
    exact (show k.val ≤ i ∨ i+1 ≤ k.val by omega).imp
      (fun e => g.monotone (show k.val ≤ i from e)) (fun e => g.monotone (show i+1 ≤ k.val from e))
  have run (b : ℕ) (small : b ≤ 2)
      (h : finrank ℂ (K {f b,f (b+1),f (b+2),f (b+3)}) + 4 ≤ finrank ℂ B + 1) :
      S.card + (S.card - 4) / 3 ≤ finrank ℂ B + 1 := by
    apply w.count_triples size (fun i => f (b+i)) _ _ (step b (by omega)) h
    · intro i j hi hj eq
      have m := congrArg Fin.val (g.injective eq)
      change (b+i) % S.card = (b+j) % S.card at m
      have reduce (k : ℕ) (hk : k < S.card) :
          (b+k) % S.card = if b+k < S.card then b+k else b+k-S.card := by
        split
        · exact Nat.mod_eq_of_lt (by omega)
        rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
      rw [reduce i hi,reduce j hj] at m
      split_ifs at m <;> omega
    intro k hk
    change CyclicGap (f (b+k)) (f (b+k+1))
    by_cases e : b+k+1 < S.card
    · exact .inl (step _ e)
    by_cases l : b+k < S.card
    · rw [val _ l,show b+k+1 = S.card by omega,
        show f S.card = g ⟨0,by omega⟩ by simp [f]]
      refine .inr ⟨g.strictMono (by simp only [Fin.lt_def]; omega),fun x => ?_⟩
      obtain ⟨j,rfl⟩ := g.surjective x
      exact ⟨g.monotone (show 0 ≤ j.val by omega),g.monotone (show j.val ≤ b+k by omega)⟩
    have red (i : ℕ) (h : S.card ≤ i) : f i = f (i-S.card) := by
      exact congrArg g (Fin.ext (Nat.mod_eq_sub_mod h))
    rw [red (b+k) (by omega),red (b+k+1) (by omega),show b+k+1-S.card = b+k-S.card+1 by omega]
    exact .inl (step _ (by omega))
  rcases w.some_four (by omega) (step 0 (by omega)) (step 1 (by omega))
      (step 2 (by omega)) (step 3 (by omega)) (step 4 (by omega)) (step 5 (by omega)) with h|h|h
  · exact run 0 (by decide) h
  · exact run 1 (by decide) h
  exact run 2 (by decide) h

end WindowWitness
end CatLib.Frobenius.External.Chord

namespace CatLib.Frobenius.External
open Boundary Disk.Cuts Module groupCohomology

theorem boundary_triples {n r d : ℕ} {S : Finset ℕ}
    (hr : 0 < r) (ok : S ⊆ Finset.Icc 1 n)
    (size : 7 ≤ S.card) (rank : d + 1 < S.card + (S.card-4)/3) : FaceDetection n r S d := by
  intro B _ dim ss
  apply joint_of_irreducible_bounded (fun f : OrderedFace n S => (f.cut r).subtype) B ss
  intro C _ irr sub b hb
  by_contra bad
  choose x hx using Chord.omitted C b ok (by omega) hb
  have w : Chord.WindowWitness C b x := ⟨hr,ok,by omega,irr,hb,bad,hx⟩
  have := w.triple_bound size
  omega

end CatLib.Frobenius.External

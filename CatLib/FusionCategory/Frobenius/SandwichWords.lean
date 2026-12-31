/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 17:07:40 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SquareZeroBlocks

/-! # Linear word lengths for detecting square-zero blocks

Given an operator X, follow the translates of its range until the
span escapes its kernel. Strict growth consumes a dimension per step.
This gives a linear bound on the length of the middle word.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.ShortSpan
open Module LinearMap
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 720000

variable {K G V : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (ρ : Representation K G V)


variable (s : Set G) (P : Submodule K V)

def spread (n : ℕ) : Submodule K V :=
  Submodule.span K {v | ∃ Y ∈ words ρ s (n+1), ∃ u ∈ P, Y u = v}

omit [FiniteDimensional K V] in
theorem spread_mono : Monotone (spread ρ s P) := by
  intro n m l
  apply Submodule.span_mono
  rintro _ ⟨Y,⟨w,p,q,rfl⟩,x,hx,rfl⟩
  exact ⟨_,⟨w,by omega,q,rfl⟩,x,hx,rfl⟩

omit [FiniteDimensional K V] in
theorem sub_spread (n : ℕ) : P ≤ spread ρ s P n := by
  intro u hu
  exact Submodule.subset_span ⟨_,⟨[],by simp,by simp,rfl⟩,u,hu,by simp⟩

omit [FiniteDimensional K V] in
theorem spread_step {n : ℕ} {a : G} (ha : a ∈ s) {v : V}
    (h : v ∈ spread ρ s P n) : ρ a v ∈ spread ρ s P (n+1) := by
  induction h using Submodule.span_induction with
  | mem _ hm =>
    obtain ⟨_,⟨w,p,q,rfl⟩,x,hx,rfl⟩ := hm
    exact Submodule.subset_span ⟨_,⟨a::w,by simpa using p,by simpa using And.intro ha q,rfl⟩,
      x,hx,by rw [List.prod_cons,map_mul,End.mul_apply]⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ u v => rw [map_add]; exact Submodule.add_mem _ u v
  | smul a _ _ v => rw [map_smul]; exact Submodule.smul_mem _ a v

theorem stable_of_generators (gen : Generates ρ s)
    (h : ∀ a ∈ s, ∀ v ∈ P, ρ a v ∈ P) (g : G) (v : V) (hv : v ∈ P) : ρ g v ∈ P := by
  have m : ρ g ∈ stage ρ s (finrank K V ^ 2) := by
    rw [full ρ s gen]; exact Submodule.subset_span (Set.mem_range_self _)
  generalize ρ g = T at m ⊢
  induction m using Submodule.span_induction with
  | mem _ hm =>
    obtain ⟨w,k,q,rfl⟩ := hm
    clear k
    induction w with
    | nil => simpa using hv
    | cons a w ih =>
      rw [List.prod_cons,map_mul,End.mul_apply]
      exact h a (q a (by simp)) _ (ih (fun x hx => q x (by simp [hx])))
  | zero => exact P.zero_mem
  | add _ _ _ _ u w => exact P.add_mem u w
  | smul a _ _ u => exact P.smul_mem a u

theorem spread_le (gen : Generates ρ s) {Q : Submodule K V} {n : ℕ}
    (room : finrank K Q < finrank K P + n) (small : spread ρ s P n ≤ Q) :
    ∀ g, ∀ x ∈ P, ρ g x ∈ Q := by
  have stop : ∃ k < n, spread ρ s P k = spread ρ s P (k+1) := by
    by_contra! bad
    have grow (k) (hk : k ≤ n) :
        finrank K P + k ≤ finrank K (spread ρ s P k) := by
      induction k with
      | zero => exact Submodule.finrank_mono (sub_spread _ _ _ _)
      | succ k ih =>
        have gt := Submodule.finrank_lt_finrank_of_lt
          (lt_of_le_of_ne (spread_mono ρ s P (Nat.le_succ k)) (bad k hk))
        exact Nat.succ_le_of_lt ((ih (by omega)).trans_lt gt)
    exact room.not_ge ((grow n le_rfl).trans (Submodule.finrank_mono small))
  obtain ⟨k,hk,e⟩ := stop
  intro g x hx
  apply small
  apply spread_mono ρ s P hk.le
  apply stable_of_generators ρ s _ gen _ g x (sub_spread ρ s P k hx)
  intro a ha v hv
  rw [e]
  exact spread_step ρ s P ha hv

theorem short_middle (gen : Generates ρ s) (X : End K V)
    (h : ∀ Y ∈ words ρ s (finrank K V - 2 * finrank K X.range + 2), X * Y * X = 0)
    (g : G) : X * ρ g * X = 0 := by
  let n := finrank K V - 2 * finrank K X.range + 1
  have room : finrank K X.ker < finrank K X.range + n := by
    have := X.finrank_range_add_finrank_ker
    unfold n
    omega
  have small : spread ρ s X.range n ≤ X.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨Y,hY,_,⟨x,rfl⟩,rfl⟩
    exact DFunLike.congr_fun (h Y hY) x
  exact LinearMap.ext fun x => spread_le ρ s X.range gen room small g (X x) ⟨x,rfl⟩

/-- The operator need only be tested when it goes from a single
eigenspace of b to a single eigenspace of a and squares to zero. -/
def Returns (a b : G) : Prop :=
  ∀ X ∈ stage ρ s (finrank K V ^ 2), X ≠ 0 → X * X = 0 →
    (∃ z : K, ρ a * X = z • X) → (∃ w : K, X * ρ b = w • X) →
    ∃ Y ∈ words ρ s (finrank K V - 2 * finrank K X.range + 2), X * Y * X ≠ 0

theorem separates_iff_returns [IsAlgClosed K] [CharZero K] (gen : Generates ρ s)
    (a b : G) : Separates ρ s ↔ Returns ρ s a b := by
  rw [← semisimple_iff ρ s gen,Returns,full ρ s gen]
  constructor
  · intro ss X m ne _ _ _
    by_contra! bad
    exact ne (sandwich_vanish ss m (short_middle ρ s gen X bad))
  intro h
  by_contra fail
  obtain ⟨P,t⟩ := obstruction ρ fail
  obtain ⟨X,m,u,v,w⟩ := t.eigen a b
  obtain ⟨_,⟨l,_,_,rfl⟩,bad⟩ := h X (t.sub m) u (t.zero _ m _ m) v w
  exact bad (t.sandwich m l.prod)

end CatLib.Frobenius.ShortSpan

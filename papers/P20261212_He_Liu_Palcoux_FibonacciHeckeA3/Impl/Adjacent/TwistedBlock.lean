/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Adjacent.TwistedGramObstruction
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Restriction.Based
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Symmetry

/-! # Extracting the nine rows from the three trace identities -/

@[expose] public section
namespace CatLib.MoritaClassification.TwistedGram
open Actions HeckeCenter.Exceptional
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

def mixedCount (i : Fin 24) (j : Fin 7) : ℕ :=
  ∑ m : Fin 2, ∑ n : Fin 2,
    rank2.paths (word i) m n * ((if m = n then Row.r2.a j else 0) + Row.r2.b j * rank2.N s₁ m n)

def heckeCount (i j : Fin 24) : ℕ :=
  ∑ k, ∑ l, rank24.paths (word i) (sigma k) l * rank24.paths (word k) j l

def exceptionalCount (τ : Fin 7 → Fin 7) (i j : Fin 7) : ℕ :=
  ∑ k, ∑ l, based k i l * based j (τ k) l

abbrev Label := Fin 24 ⊕ Fin 7

def select : Fin 9 → Label :=
  ![.inl 0,.inl 1,.inl 2,.inl 4,.inr 0,.inr 1,.inr 5,.inl 23,.inr 6]

def entry (τ : Fin 7 → Fin 7) : Label → Label → ℕ
  | .inl i, .inl j => heckeCount i j
  | .inr i, .inr j => exceptionalCount τ i j
  | .inl i, .inr j => mixedCount i j
  | .inr i, .inl j => mixedCount j i

def permute : Fin 7 → Fin 7 := ![0,2,1,4,3,5,6]

private def testEntry (sw : Bool) (i j : Fin 9) : Prop :=
    (entry (if sw then permute else id) (select i) (select j) : ℤ) = block sw i j

private instance testEntryDecidable (sw : Bool) (i j : Fin 9) :
    Decidable (testEntry sw i j) := by unfold testEntry; infer_instance

private theorem verify : ∀ (sw : Bool) (i j : Fin 9),
    testEntry sw i j := by decide +kernel

/-- A simultaneous integral factor for the three traces would restrict
to the nine impossible rows. -/
theorem obstruction {n : ℕ} (P : Label → Fin n → ℕ)
    (τ : Equiv.Perm (Fin 7)) (choice : τ = 1 ∨ ∀ i, τ i = permute i)
    (hecke : ∀ i j, (∑ t, P (.inl i) t * P (.inl j) t) = heckeCount i j)
    (dual : ∀ i j, (∑ t, P (.inr i) t * P (.inr j) t) = exceptionalCount τ i j)
    (mixed : ∀ i j, (∑ t, P (.inl i) t * P (.inr j) t) = mixedCount i j) : False := by
  have eq (i j : Label) : (∑ t, P i t * P j t) = entry τ i j := by
    cases i <;> cases j
    · exact hecke _ _
    · exact mixed _ _
    · exact (Finset.sum_congr rfl (fun _ _ => mul_comm ..)).trans (mixed _ _)
    · exact dual _ _
  obtain ⟨sw,r⟩ : ∃ sw : Bool, (τ : Fin 7 → Fin 7) = if sw then permute else id := by
    rcases choice with rfl|q
    · exact ⟨false,rfl⟩
    · exact ⟨true,funext q⟩
  apply impossible sw (Matrix.of fun i t => (P (select i) t : ℤ)) (by intros; exact Int.natCast_nonneg _)
  intro i j
  simp only [dotProduct, Matrix.of_apply, ← Nat.cast_mul, ← Nat.cast_sum, eq, r]
  exact verify sw i j

end CatLib.MoritaClassification.TwistedGram

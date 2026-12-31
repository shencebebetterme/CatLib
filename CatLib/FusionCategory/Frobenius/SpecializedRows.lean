/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 00:59:18 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SpecializedSamples

/-! # Uniform control of the rows and columns in the pentagon test -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.AlgebraicPoints
open Module Function Filter Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 235000

open Sphere Hodge Hodge.Weighted External groupCohomology
variable {r : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

variable {I J K : Type}

theorem Vectors.zero : Vectors (fun _ : I => (0 : V)) (fun _ _ => 0) := by
  intro i
  simp only [map_zero]
  exact Tracks.zero

theorem Vectors.neg {a : I → V} {A : Stage → I → V} (h : Vectors a A) :
    Vectors (fun i => -a i) (fun s i => -A s i) := by
  simpa only [zero_sub] using (Vectors.zero (V := V)).sub h

theorem Tracks.split {a : (I ⊕ J) × K → ℂ} {A : Stage → (I ⊕ J) × K → ℂ}
    (l : Tracks (fun p : I × K => a (.inl p.1,p.2)) (fun s p => A s (.inl p.1,p.2)))
    (r : Tracks (fun p : J × K => a (.inr p.1,p.2)) (fun s p => A s (.inr p.1,p.2))) :
    Tracks a A := by
  constructor
  · filter_upwards [l.mem,r.mem] with s u v
    rintro (⟨i|j,k⟩)
    · exact u (i,k)
    exact v (j,k)
  filter_upwards [l.eq,r.eq] with s u v
  rintro (⟨i|j,k⟩)
  · exact u (i,k)
  exact v (j,k)

namespace Problem

theorem all_rows {P : Stage → I × Row r → Prop}
    (a : ∀ᶠ s in atTop, ∀ i, P s (i,.start))
    (b : ∀ᶠ s in atTop, ∀ p : I × Ordered r 4, P s (p.1,.normalize p.2))
    (c : ∀ᶠ s in atTop, ∀ i, P s (i,.turn))
    (l : ∀ e, ∀ᶠ s in atTop, ∀ i, P s (i,.left e))
    (m : ∀ e, ∀ᶠ s in atTop, ∀ i, P s (i,.right e))
    (n : ∀ e, ∀ᶠ s in atTop, ∀ i, P s (i,.period e)) :
    ∀ᶠ s in atTop, ∀ p, P s p := by
  filter_upwards [a,b,c,eventually_all.mpr l,eventually_all.mpr m,eventually_all.mpr n]
    with s a b c l m n
  rintro ⟨i,p⟩
  cases p with
  | start => exact a i
  | normalize g => exact b (i,g)
  | turn => exact c i
  | left e => exact l e i
  | right e => exact m e i
  | period e => exact n e i

theorem row_vectors {v : I → Row r → V} {w : Stage → I → Row r → V}
    (a : Vectors (fun i => v i .start) (fun s i => w s i .start))
    (b : Vectors (fun p : I × Ordered r 4 => v p.1 (.normalize p.2))
      (fun s p => w s p.1 (.normalize p.2)))
    (c : Vectors (fun i => v i .turn) (fun s i => w s i .turn))
    (l : ∀ e, Vectors (fun i => v i (.left e)) (fun s i => w s i (.left e)))
    (m : ∀ e, Vectors (fun i => v i (.right e)) (fun s i => w s i (.right e)))
    (n : ∀ e, Vectors (fun i => v i (.period e)) (fun s i => w s i (.period e))) :
    Vectors (fun p : I × Row r => v p.1 p.2) (fun s p => w s p.1 p.2) := by
  intro j
  constructor
  · exact all_rows (a j).mem (b j).mem (c j).mem (fun e => (l e j).mem)
      (fun e => (m e j).mem) (fun e => (n e j).mem)
  exact all_rows (a j).eq (b j).eq (c j).eq (fun e => (l e j).eq)
    (fun e => (m e j).eq) (fun e => (n e j).eq)

theorem scalar_rows {v : I → Row r → V} {w : Stage → I → Row r → V}
    (h : Vectors (fun p : I × Row r => v p.1 p.2) (fun s p => w s p.1 p.2)) :
    Tracks (fun p : I × Idx V × Row r => components (v p.1) p.2)
      (fun s p => components (w s p.1) p.2) := by
  have t : Tracks (fun p : Idx V × I × Row r => coord p.1 (v p.2.1 p.2.2))
      (fun s p => coord p.1 (w s p.2.1 p.2.2)) := Tracks.assemble h
  exact t.reindex (fun p : I × Idx V × Row r => (p.2.1,p.1,p.2.2))

theorem directions_fixed (f : Flag) :
    Vectors (fun i : Vertex V => directions V i f) (fun _ i => directions V i f) := by
  intro j
  refine ⟨(Tracks.of_finite _).mem,Eventually.of_forall fun s i => ?_⟩
  change atPoint s (coord j (directions V i f)) = coord j (directions V i f)
  simp only [directions,Pi.basis_apply,Pi.single_apply]
  split
  · have e : coord j (base V i.snd) = entry j i.snd (1 : End ℂ V) := rfl
    rw [e,entry_one]
    split <;> simp
  simp

end Problem

end CatLib.Frobenius.AlgebraicPoints

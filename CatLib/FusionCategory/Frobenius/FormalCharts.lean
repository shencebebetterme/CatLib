/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 09:53:58 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SuccessiveLifts

/-! # Lifting bounded functions on a projective atlas -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
variable {R K : Type} [CommRing R] [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {r : R →+* K} {S : Subring K} {x y : R} {n : ℕ}
variable {I : Type} {f : I → Rˣ} {U : I → Subring K} {T : I → I → Subring K}
    {d : ℕ}

/-- Regular functions on the individual charts and on their overlaps. -/
structure Atlas (p : ℕ) (r : R →+* K) (f : I → Rˣ) (U : I → Subring K)
    (T : I → I → Subring K) where
  chart : ∀ i, Levels p r (U i)
  cross : ∀ i j, Levels p r (T i j)
  left : ∀ i j n, (chart i).ring n ≤ (cross i j).ring n
  right : ∀ i j n, (chart j).ring n ≤ (cross i j).ring n
  ratio : ∀ i j, ((f i)⁻¹).val * (f j).val ∈ (chart i).regular

/-- Splitting the additive Čech problem for the d-th twist. -/
def Split (w : I → K) (U : I → Subring K) (T : I → I → Subring K) (d : ℕ) : Prop :=
  ∀ b : I → K, (∀ i j, (b i - b j) / (w i)^d ∈ T i j) →
    ∃ a : K, ∀ i, (a - b i) / (w i)^d ∈ U i

def weights (r : R →+* K) (f : I → Rˣ) : I → K := fun i => r (f i).val

def scale (u : Rˣ) (d : ℕ) (x : R) : R := (u⁻¹).val^d*x

omit [CharP K p] [Fact p.Prime] in
theorem scale_mod (u : Rˣ) (d : ℕ) (x : R) : r (scale u d x) = r x / (r u.val)^d := by
  have eq : r (u⁻¹).val = (r u.val)⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← map_mul]; simp)
  rw [scale,map_mul,map_pow,eq,inv_pow,div_eq_mul_inv,mul_comm]

namespace Atlas

variable (A : Atlas p r f U T)

def At (d n : ℕ) (x : R) : Prop := ∀ i, scale (f i) d x ∈ (A.chart i).ring n

def Section (d : ℕ) : Set R := {x | ∀ i, scale (f i) d x ∈ (A.chart i).regular}

omit [CharP K p] [Fact p.Prime] in
theorem cross_mem (i j : I) (h : scale (f j) d x ∈ (A.chart j).ring n) :
    scale (f i) d x ∈ (A.cross i j).ring n := by
  have m := A.left i j n ((A.chart i).all_iff.mp (A.ratio i j) n)
  have u := ((A.cross i j).ring n).mul_mem (((A.cross i j).ring n).pow_mem m d)
    (A.right _ _ _ h)
  unfold scale at *
  rw [mul_pow,mul_assoc,← mul_assoc ((f j).val^d),← mul_pow,Units.mul_inv,one_pow,one_mul] at u
  exact u

omit [CharP K p] [Fact p.Prime] in
theorem local_extend (h : A.At d n x) (i) :
    ∃ b : R, scale (f i) d (x+(p:R)^n*b) ∈ (A.chart i).ring (n+1) := by
  obtain ⟨a,m⟩ := (A.chart i).extend (h i)
  refine ⟨(f i).val^d*a,?_⟩
  rw [scale,mul_add,mul_left_comm _ ((p:R)^n),← mul_assoc (((f i)⁻¹).val^d),← mul_pow,Units.inv_mul,one_pow,one_mul]
  exact m

variable [CharZero R] [IsDomain R]

theorem compatible (b : I → R)
    (h : ∀ i, scale (f i) d (x+(p:R)^n*b i) ∈ (A.chart i).ring (n+1)) (i j : I) :
    (r (b i) - r (b j)) / (weights r f i)^d ∈ T i j := by
  have l := A.left i j _ (h i)
  have m := ((A.cross i j).ring (n+1)).sub_mem l (A.cross_mem i j (h j))
  have e : scale (f i) d (x+(p:R)^n*b i) - scale (f i) d (x+(p:R)^n*b j) =
      (p:R)^n * scale (f i) d (b i - b j) := by unfold scale; ring
  rw [e] at m
  rw [← map_sub,weights,← scale_mod]
  exact (A.cross i j).last m

variable (red : Reduction p r) (van : Split (weights r f) U T d)
include red van

theorem extend (h : A.At d n x) : ∃ a : R, A.At d (n+1) (x+(p:R)^n*a) := by
  choose b hb using A.local_extend h
  obtain ⟨u,hu⟩ := van (r ∘ b) (A.compatible b hb)
  obtain ⟨a,rfl⟩ := red.onto u
  refine ⟨a,fun i => ?_⟩
  have m : r (scale (f i) d (a-b i)) ∈ U i := by
    rw [scale_mod,map_sub]
    exact hu i
  have t := ((A.chart i).ring (n+1)).add_mem (hb i) ((A.chart i).adjust (n := n) m)
  convert t using 1
  unfold scale
  ring

theorem lift [IsAdicComplete (Ideal.span {(p : R)}) R] {a : K}
    (h : ∀ i, a/(weights r f i)^d ∈ U i) : ∃ y ∈ A.Section d, r y = a := by
  obtain ⟨x,rfl⟩ := red.onto a
  have m : A.At d 1 x := by
    intro i
    rw [(A.chart i).first,Subring.mem_comap,scale_mod]
    exact h i
  have closed (n : ℕ) (x y) (hx : A.At d (n+1) x) (dv : (p : R)^(n+1) ∣ y-x) :
      A.At d (n+1) y := by
    intro i
    apply (A.chart i).congr (hx i)
    rw [scale,scale,← mul_sub]
    exact dvd_mul_of_dvd_right dv _
  obtain ⟨y,e,t⟩ := successive red (fun n => A.At d (n+1))
    (fun _ _ u => A.extend red van u) closed x m
  refine ⟨y,fun i => (A.chart i).all_iff.mpr ?_,e⟩
  rintro (_|n)
  · rw [(A.chart i).start]; exact Subring.mem_top _
  exact t n i

end Atlas

end CatLib.Frobenius.External.Companion.Specialization

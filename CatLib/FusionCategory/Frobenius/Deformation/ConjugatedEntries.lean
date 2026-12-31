/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 06:07:11 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Deformation.BoundedConstants

/-! # Adic control of an operator known only through conjugation

For a simple system the image spans its whole endomorphism algebra.
Thus the conjugation action extends coordinate by coordinate on a
parameter space on which the group words vary continuously.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Deformation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open Module IsLocalRing Filter Topology
variable {G R K D : Type} [TopologicalSpace G] [CommRing R] [IsLocalRing R]
    [Field K] [Algebra R K] [Fintype D] [DecidableEq D]
    {f g : G → K}
variable [Group G] {L : MRep G D R} {ι : R →+* K}
    {V : Type} [AddCommGroup V] [Module K V] {ρ : Representation K G V}
variable {X : Type} [TopologicalSpace X] {a : X → G → G}

omit [Group G] in
theorem Bounded.comp (u : Bounded R f) {z : X → G} (v : Continuous z) :
    Bounded R (fun x => f (z x)) := by
  obtain ⟨M,w,h,e⟩ := u
  exact ⟨_,w,fun _ => h _,fun n x => (v.tendsto _).eventually (e n (z x))⟩

omit [Group G] in
theorem Bounded.matrix_det {A : G → Matrix D D K} (u : ∀ i j, Bounded R (fun g => A g i j)) :
    Bounded R (fun g => (A g).det) := by
  simp_rw [Matrix.det_apply,Units.smul_def,← Int.cast_smul_eq_zsmul K,smul_eq_mul]
  exact Bounded.sum _ fun s => (Bounded.constant R _).mul (Bounded.prod _ fun i => u (s i) i)

/-- At this parameter the action on the system is conjugation by the
specified unit. There need not be a continuous family of such units. -/
def ActsAt (a : X → G → G) (ρ : Representation K G V) (x : X) (T : (End K V)ˣ) : Prop :=
  ∀ g, T.val * ρ g = ρ (a x g) * T.val

variable [FiniteDimensional K V] [IsAlgClosed K]

theorem Coefficients.conjugated (t : Adic L)
    (c : Coefficients (scalar (algebraMap R K) L) ρ) (s : ρ.IsIrreducible)
    (h : ∀ g, Continuous (fun x => a x g)) (M : End K V) (p : End K V →ₗ[K] K) :
    ∃ f : X → K, Bounded R f ∧ ∀ x T, ActsAt a ρ x T →
      f x = p (T.val * M * (T⁻¹).val) := by
  have u : M ∈ Submodule.span K (range ρ) := by rw [spans s]; exact Submodule.mem_top
  induction u using Submodule.span_induction with
  | mem M v =>
    obtain ⟨g,rfl⟩ := v
    refine ⟨_,(c.linear t p).comp (h g),fun x T w => ?_⟩
    rw [w g,mul_assoc,Units.mul_inv,mul_one]
  | zero => exact ⟨_,Bounded.constant R 0,fun _ _ _ => by simp⟩
  | add x y _ _ i j =>
    obtain ⟨_,b,e⟩ := i
    obtain ⟨_,d,w⟩ := j
    exact ⟨_,b.add d,fun z T u => by rw [mul_add,add_mul,map_add,e z T u,w z T u]⟩
  | smul v x _ i =>
    obtain ⟨_,b,e⟩ := i
    exact ⟨_,(Bounded.constant R v).mul b,fun z T u => by
      rw [mul_smul_comm,smul_mul_assoc,map_smul,smul_eq_mul,e z T u]⟩

omit [IsAlgClosed K] in
theorem conjugation_entry (P Q : Matrix D D K) (j k : D) :
    ∑ i : D, (P * Matrix.single i j (1 : K) * Q) i k = (P.trace • Q) j k := by
  rw [Matrix.smul_apply,smul_eq_mul,Matrix.trace,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mul_apply,Finset.sum_eq_single j]
  · rw [Matrix.mul_single_apply_same,mul_one]; rfl
  · intro b _ ne
    simp [Matrix.mul_apply,Ne.symm ne]
  · simp

end CatLib.Frobenius.Deformation

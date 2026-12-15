module

public import CatLib.FusionCategory.Frobenius.TripleGrowth
public import CatLib.FusionCategory.Frobenius.LocalCodimension

/-! # A rank bound from disjoint triples of marks -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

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

/-- Starting from six marks, each additional interior triple costs
at least four dimensions. -/
theorem triple_bound (size : 7 ≤ S.card) :
    S.card + (S.card - 7) / 3 ≤ finrank ℂ B + 1 := by
  let g := S.orderIsoOfFin rfl
  let pos (x : S) := (g.symm x).val
  let P (k : ℕ) : Set S := {x | pos x < k}
  have at_g (i : Fin S.card) : pos (g i) = i.val := by simp [pos]
  have gap (i j : Fin S.card) (h : i.val + 1 = j.val) : Gap (g i) (g j) := by
    refine ⟨g.strictMono (by omega),fun x => ?_⟩
    obtain ⟨k,rfl⟩ := g.surjective x
    exact (show k ≤ i ∨ j ≤ k by omega).imp (fun e => g.monotone e) (fun e => g.monotone e)
  let t : Fin 6 → S := g ∘ Fin.castLE (show 6 ≤ S.card by omega)
  have step (i j : Fin 6) (h : i.val+1 = j.val) : Gap (t i) (t j) := gap _ _ h
  have mem (k : ℕ) (hk : 6 ≤ k) (i : Fin 6) : t i ∈ P k := by
    change pos (g _) < k
    rw [at_g,Fin.val_castLE]; omega
  have base (k : ℕ) (lo : 6 ≤ k) (hi : k ≤ S.card) :
      finrank ℂ (K (P k)) + k ≤ finrank ℂ B + 1 := by
    let f : Fin k → S := g ∘ Fin.castLE hi
    have inj : Function.Injective f := g.injective.comp (Fin.castLE_injective hi)
    let A := Finset.univ.image f
    have card : A.card = k := by simp [A,Finset.card_image_of_injective _ inj]
    have eq : (A : Set S) = P k := by
      ext i
      simp only [A,Finset.mem_coe,Finset.mem_image,Finset.mem_univ,true_and]
      constructor
      · rintro ⟨j,rfl⟩
        change pos (g _) < k
        rw [at_g,Fin.val_castLE]; exact j.isLt
      intro h
      refine ⟨⟨pos i,h⟩,?_⟩
      exact g.apply_symm_apply i
    have m (i : Fin 6) : t i ∈ A := show t i ∈ (A : Set S) by rw [eq]; exact mem k lo i
    have h := w.kernel_codimension (by omega) (step 0 1 rfl) (step 1 2 rfl) (step 2 3 rfl)
      (step 3 4 rfl) (step 4 5 rfl) (m 0) (m 1) (m 2) (m 3) (m 4) (m 5)
    rwa [eq,card] at h
  have grow (k : ℕ) (lo : 6 ≤ k) (hi : k + 3 < S.card) :
      finrank ℂ (K (P (k+3))) + 4 ≤ finrank ℂ (K (P k)) := by
    let a : Fin S.card := ⟨k-1,by omega⟩
    let l : Fin S.card := ⟨k,by omega⟩
    let i : Fin S.card := ⟨k+1,by omega⟩
    let m : Fin S.card := ⟨k+2,by omega⟩
    let b : Fin S.card := ⟨k+3,by omega⟩
    apply w.triple_step (P := P (k+3)) (Q := P k) (fun x (h : pos x < k) => show pos x < k+3 by omega)
      (step 0 1 rfl) (mem k lo 0) (mem k lo 1)
      (gap a l (by simp [a,l]; omega)) (gap l i rfl) (gap i m rfl) (gap m b rfl)
    all_goals simp [P,pos,l,i,m]
  have bound (k : ℕ) (lo : 6 ≤ k) (hi : k < S.card) :
      finrank ℂ (K (P k)) + k + (k-6)/3 ≤ finrank ℂ B + 1 := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases h : k < 9
      · have := base k lo hi.le
        omega
      have e := grow (k-3) (by omega) (by omega)
      rw [Nat.sub_add_cancel (by omega : 3 ≤ k)] at e
      have := ih (k-3) (by omega) (by omega) (by omega)
      omega
  let j : Fin S.card := ⟨S.card-1,by omega⟩
  have m := mem (S.card-1) (by omega)
  have last := w.kernel_step (P := Set.univ) (Q := P (S.card-1)) (Set.subset_univ _)
    (step 0 1 rfl) (m 0) (m 1) (Set.mem_univ (g j)) (by simp [P,at_g,j])
  have := bound (S.card-1) (by omega) (by omega)
  omega

end WindowWitness
end CatLib.Frobenius.External.Chord

namespace CatLib.Frobenius.External
open Boundary Disk.Cuts Module groupCohomology

theorem boundary_triples {n r d : ℕ} {S : Finset ℕ}
    (hr : 0 < r) (ok : S ⊆ Finset.Icc 1 n)
    (size : 7 ≤ S.card) (rank : d + 1 < S.card + (S.card-7)/3) : FaceDetection n r S d := by
  intro B _ dim ss
  apply joint_of_irreducible_bounded (fun f : OrderedFace n S => (f.cut r).subtype) B ss
  intro C _ irr sub b hb
  by_contra bad
  choose x hx using Chord.omitted C b ok (by omega) hb
  have w : Chord.WindowWitness C b x := ⟨hr,ok,by omega,irr,hb,bad,hx⟩
  have := w.triple_bound size
  omega

end CatLib.Frobenius.External

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 06:17:13 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.WindowSupport

/-! # Detection with one more mark than the coefficient dimension

At the first mark the two short twists in opposite directions commute.
If the number of marks is at least eight, each difference applied to
the first primitive lies on the line joining it to the neighboring
primitive on that side. Commutation would identify the two neighbors.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {n r : ℕ} {S : Finset ℕ}
    {B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S)} [FiniteDimensional ℂ B]
    {β : cocycles₁ B} {x : S → B}
local notation "T" => bothEnds (S := S) n r
local notation "F" => delta (homogeneous β)
local notation "v" => (fun i => (x i,(1 : ℂ)))

namespace WindowWitness
variable (w : WindowWitness B β x)
include w

omit [FiniteDimensional ℂ B] in
theorem incompatible {i j k l m : S} (hl : l ≠ i) (hl' : l ≠ k) (hm : m ≠ i) (hm' : m ≠ j)
    (u : F i j (v i) ≠ 0) (z : F i k (v i) ≠ 0)
    (a : ∃ t : ℂ, F i j (v i) = t • (v i - v l))
    (b : ∃ s : ℂ, F i k (v i) = s • (v i - v m))
    (neq : v l ≠ v m) : False := by
  obtain ⟨t,ht⟩ := a
  obtain ⟨s,hs⟩ := b
  have nt : t ≠ 0 := by rintro rfl; exact u (ht.trans (zero_smul _ _))
  have ns : s ≠ 0 := by rintro rfl; exact z (hs.trans (zero_smul _ _))
  have eq := LinearMap.congr_fun (w.rules.touch i j k).eq (v i)
  rw [End.mul_apply,End.mul_apply,hs,ht,map_smul,map_smul,map_sub,map_sub,
    w.support i j m hm hm',w.support i k l hl hl',sub_zero,sub_zero,ht,hs,
    smul_smul,smul_smul,mul_comm t s] at eq
  exact neq (sub_right_inj.mp (smul_right_injective _ (mul_ne_zero ns nt) eq))

theorem strict (size : 8 ≤ S.card) : S.card ≤ finrank ℂ B := by
  by_contra! dim
  let g := S.orderIsoOfFin rfl
  let t : Fin 8 → S := g ∘ Fin.castLE size
  have gap (i j : Fin S.card) (h : i.val + 1 = j.val) : Gap (g i) (g j) := by
    refine ⟨g.strictMono (by omega),fun x => ?_⟩
    obtain ⟨k,rfl⟩ := g.surjective x
    exact (show k ≤ i ∨ j ≤ k by omega).imp (fun e => g.monotone e) (fun e => g.monotone e)
  have step (i j : Fin 8) (h : i.val+1 = j.val) : Gap (t i) (t j) := gap _ _ h
  let p := g ⟨S.card-2,by omega⟩
  let q := g ⟨S.card-1,by omega⟩
  have pq : Gap p q := gap _ _ (by simp; omega)
  have before : t 5 < p := g.strictMono (show Fin.castLE size 5 < _ by
    simp only [Fin.lt_def,Fin.val_castLE]; omega)
  have first (i) : t 0 ≤ i := by
    obtain ⟨k,rfl⟩ := g.surjective i
    exact g.monotone (show Fin.castLE size 0 ≤ k by simp [Fin.le_def])
  have last (i) : i ≤ q := by
    obtain ⟨k,rfl⟩ := g.surjective i
    exact g.monotone (show k.val ≤ S.card-1 by omega)
  have ab := step 0 1 rfl
  have bc := step 1 2 rfl
  have cd := step 2 3 rfl
  have de := step 3 4 rfl
  have ef := step 4 5 rfl
  have fg := step 5 6 rfl
  have gh := step 6 7 rfl
  have a := ab.lt
  have b := bc.lt
  have c := cd.lt
  have d := de.lt
  have e := ef.lt
  have f := fg.lt
  have h := gh.lt
  have r₁ := pq.lt
  have r₂ : t 6 < q := (show t 6 ≤ p from (fg.out p).resolve_left (not_le.mpr before)).trans_lt r₁
  clear gap step
  obtain ⟨j,hj,hit⟩ := w.reaches (t 0) pq (by grind) (by grind)
  apply w.incompatible (l := t 1) (m := q) (by grind) (by grind) (by grind) (by grind)
    (w.short ab bc).1 hit
  · apply w.endpoint_line (by omega) dim cd de ef fg gh a.ne (by grind)
    intro k l ki km li lm
    have := ab.out k
    have := ab.out l
    have := bc.out k
    have := bc.out l
    have := first k
    have := first l
    clear first last
    unfold Separated; grind (splits := 20)
  · apply w.endpoint_line (by omega) dim bc cd de ef fg (by grind) (by grind)
    intro k l ki km li lm
    have := pq.out k
    have := pq.out l
    have := first k
    have := first l
    have := last k
    have := last l
    clear first last
    unfold Separated; grind (splits := 20)
  intro eq
  exact (w.short bc cd).1 ((congrArg (F (t 1) (t 3)) eq).trans
    (w.support _ _ q (by grind) (by grind)))

end WindowWitness
end CatLib.Frobenius.External.Chord

namespace CatLib.Frobenius.External
open Boundary Disk.Cuts Module groupCohomology

theorem boundary_endpoints {n r d : ℕ} {S : Finset ℕ}
    (hr : 0 < r) (ok : S ⊆ Finset.Icc 1 n)
    (size : 8 ≤ S.card) (rank : d + 1 ≤ S.card) : FaceDetection n r S d := by
  intro B _ dim ss
  apply joint_of_irreducible_bounded (fun f : OrderedFace n S => (f.cut r).subtype) B ss
  intro C _ irr sub b hb
  by_contra bad
  choose x hx using Chord.omitted C b ok (by omega) hb
  have w : Chord.WindowWitness C b x := ⟨hr,ok,by omega,irr,hb,bad,hx⟩
  have := w.strict size
  omega

end CatLib.Frobenius.External

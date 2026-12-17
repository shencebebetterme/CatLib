/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 05:53:43 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketChain

/-! # Full support of a relation among local boundary primitives

Short diagonals propagate_relation each nonzero coefficient two steps in either
direction. A long diagonal on the first six marks joins the two parities.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

variable {n r : ℕ} {S : Finset ℕ}

private theorem propagate_relation (size : 6 ≤ S.card) (P : S → Prop)
    (two : ∀ {a b c : S}, Gap a b → Gap b c → (P a ↔ P c))
    (middle : ∀ {u w : S}, Gap u w → P u ∨ P w)
    (right : ∀ {a l u w d e : S}, Gap a l → Gap l u → Gap u w → Gap w d → Gap d e → P u → P e)
    (left : ∀ {a l u w d e : S}, Gap a l → Gap l u → Gap u w → Gap w d → Gap d e → P w → P a) :
    ∀ i, P i := by
  let f := S.orderIsoOfFin rfl
  have gap (i j : Fin S.card) (e : i.val+1 = j.val) : Gap (f i) (f j) := by
    refine ⟨f.strictMono (by omega),fun x => ?_⟩
    obtain ⟨k,rfl⟩ := f.surjective x
    exact (show k ≤ i ∨ j ≤ k by omega).imp (fun a => f.monotone a) (fun a => f.monotone a)
  let t : Fin 6 → S := f ∘ Fin.castLE size
  have g (i j : Fin 6) (h : i.val+1 = j.val) : Gap (t i) (t j) := gap _ _ h
  have a := g 0 1 rfl
  have b := g 1 2 rfl
  have c := g 2 3 rfl
  have d := g 3 4 rfl
  have e := g 4 5 rfl
  obtain ⟨p,q⟩ : P (t 0) ∧ P (t 1) := by
    rcases middle c with h|h
    · exact ⟨(two a b).mpr h,(two b c).mpr ((two d e).mpr (right a b c d e h))⟩
    exact ⟨left a b c d e h,(two b c).mpr h⟩
  intro x
  obtain ⟨i,rfl⟩ := f.surjective x
  induction val : i.val using Nat.strong_induction_on generalizing i with
  | h k ih =>
    by_cases z : k = 0
    · rwa [show i = Fin.castLE size (0 : Fin 6) by ext; simp; omega]
    by_cases o : k = 1
    · rwa [show i = Fin.castLE size (1 : Fin 6) by ext; simp; omega]
    let j : Fin S.card := ⟨k-2,by omega⟩
    let l : Fin S.card := ⟨k-1,by omega⟩
    exact (two (gap j l (by simp [j,l]; omega)) (gap l i (by simp [l]; omega))).mp
      (ih (k-2) (by omega) j rfl)

variable (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S)) [FiniteDimensional ℂ B]
    (hr : 0 < r) (ok : S ⊆ Finset.Icc 1 n) (size : 6 ≤ S.card)
    (irr : B.ρ.IsIrreducible) (b : cocycles₁ B)
    (hb : ∀ f : OrderedFace n S, TrivialAlong b (f.cut r).subtype)
    (bad : H1π B b ≠ 0) (x : S → B)
    (hx : ∀ k i j : S, i ≠ k → j ≠ k → bothEnds n r i j ∈ fixesNegative b (x k))

include hr ok size irr hb bad hx

theorem relation_support (c : S → ℂ) (rel : ∑ i, c i • (x i,(1 : ℂ)) = 0)
    {i : S} (hi : c i ≠ 0) : ∀ j, c j ≠ 0 := by
  let v (i : S) : B × ℂ := (x i,1)
  let F := delta (homogeneous b)
  have zero (i j k : S) : F i j (v k) = 0 ↔ bothEnds n r i j ∈ fixesNegative b (x k) :=
    zero_iff b _ _
  have support (i j k : S) (a : k ≠ i) (c : k ≠ j) : F i j (v k) = 0 :=
    (zero _ _ _).mpr (hx k i j a.symm c.symm)
  have sees (i : S) {p q : S} (h : Gap p q) (a : p ≠ i) (c : q ≠ i) :
      ∃ j, (j = p ∨ j = q) ∧ F i j (v i) ≠ 0 := by
    by_contra! t
    apply bad
    apply packet_detect B b ok (by omega) hb hr irr h (x i)
    intro j
    by_cases e : j = i
    · subst j
      exact (fixesNegative b _).mul_mem ((zero _ _ _).mp (t p (.inl rfl)))
        ((fixesNegative b _).inv_mem ((zero _ _ _).mp (t q (.inr rfl))))
    exact (fixesNegative b _).mul_mem (hx i j p e a)
      ((fixesNegative b _).inv_mem (hx i j q e c))
  have hit {y j : S} (cy : c y ≠ 0) (a : F y j (v y) ≠ 0) : c j ≠ 0 := by
    intro h
    have z := congrArg (F y j) (show ∑ i, c i • v i = 0 from rel)
    rw [map_sum,map_zero,Finset.sum_eq_single y,map_smul] at z
    · exact smul_ne_zero cy a z
    · intro m _ hm
      by_cases g : m = j
      · rw [g,h,zero_smul,map_zero]
      rw [map_smul,support _ _ _ hm g,smul_zero]
    simp
  have side {a d : S} (g : Gap a d) : F a d = 0 := by
    have detect : DetectsPackets (send b) := detects_packets B hr ok (by omega) irr b hb bad
    have t := detect.side ok g
    have e : homogeneous b (bothEnds n r a d) = homogeneous b 1 :=
      (same b).mpr (t.trans (map_one _).symm)
    simp only [F,delta,e,map_one,sub_self]
  have short {a d e : S} (u : Gap a d) (w : Gap d e) :
      F a e (v a) ≠ 0 ∧ F e a (v e) ≠ 0 := by
    have l := u.lt
    have t := w.lt
    constructor
    · obtain ⟨j,rfl|rfl,h⟩ := sees a w (by grind) (by grind)
      · simp [side u] at h
      exact h
    obtain ⟨j,rfl|rfl,h⟩ := sees e u (by grind) (by grind)
    · exact h
    rw [show F e j = F j e from (laws ok (homogeneous b) hr).symm e j,side w,LinearMap.zero_apply] at h
    contradiction
  apply propagate_relation size (fun j => c j ≠ 0)
  · intro a d e u w
    exact ⟨fun p => hit p (short u w).1,fun p => hit p (short u w).2⟩
  · intro u w uw
    by_cases h : i = u ∨ i = w
    · grind
    obtain ⟨j,hj,h⟩ := sees i uw (by grind) (by grind)
    have := hit hi h
    grind
  · intro a l u w d e al lu uw wd de h
    exact hit h ((extension_right ok al lu.lt uw wd de.lt).long hr ok (by omega) irr
      b hb bad v support c rel h (short uw wd).1)
  intro a l u w d e al lu uw wd de h
  exact hit h ((extension_left ok al.lt lu uw wd.lt de).long hr ok (by omega) irr
    b hb bad v support c rel h (short lu uw).2)

end CatLib.Frobenius.External.Chord

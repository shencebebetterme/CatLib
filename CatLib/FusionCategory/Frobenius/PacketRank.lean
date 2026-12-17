/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 01:27:53 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketDetectionNormal
public import CatLib.FusionCategory.Frobenius.StrictFamily

/-! # Boundary detection above the coefficient rank plus two

Omit two consecutive marks. The remaining local primitives in homogeneous
coordinates satisfy the strict dimension inequality because each can be
tested by the motion of a packet among the omitted marks and also by the
motion of a different packet among the retained marks.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {n r : ℕ} {S : Finset ℕ}

namespace Chord

theorem three_gaps (size : 6 ≤ S.card) :
    ∃ p q : S, Gap p q ∧ ∀ i : S, ∃ a b : S, Gap a b ∧
      a ≠ p ∧ a ≠ q ∧ b ≠ p ∧ b ≠ q ∧ a ≠ i ∧ b ≠ i := by
  let u := S.orderIsoOfFin rfl
  have gap (i j : Fin S.card) (e : i.val + 1 = j.val) : Gap (u i) (u j) := by
    refine ⟨u.strictMono (by omega),fun x => ?_⟩
    obtain ⟨k,rfl⟩ := u.surjective x
    exact (show k ≤ i ∨ j ≤ k by omega).imp (fun h => u.monotone h) (fun h => u.monotone h)
  let a : Fin 6 → Fin S.card := Fin.castLE size
  have inj : Function.Injective (u ∘ a) := u.injective.comp (Fin.castLE_injective _)
  refine ⟨_,_,gap (a 0) (a 1) rfl,fun i => ?_⟩
  by_cases e : u (a 2) ≠ i ∧ u (a 3) ≠ i
  · exact ⟨_,_,gap (a 2) (a 3) rfl,inj.ne (by decide : (2 : Fin 6) ≠ 0),
      inj.ne (by decide : (2 : Fin 6) ≠ 1),inj.ne (by decide : (3 : Fin 6) ≠ 0),
      inj.ne (by decide : (3 : Fin 6) ≠ 1),e⟩
  refine ⟨_,_,gap (a 4) (a 5) rfl,inj.ne (by decide : (4 : Fin 6) ≠ 0),
    inj.ne (by decide : (4 : Fin 6) ≠ 1),inj.ne (by decide : (5 : Fin 6) ≠ 0),
    inj.ne (by decide : (5 : Fin 6) ≠ 1),?_⟩
  have h (k : Fin 6) (a2 : (2 : Fin 6) ≠ k) (a3 : (3 : Fin 6) ≠ k) : u (a k) ≠ i := by
    rintro rfl
    exact e ⟨inj.ne a2,inj.ne a3⟩
  exact ⟨h _ (by decide) (by decide),h _ (by decide) (by decide)⟩

theorem packet_joint (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S)) [FiniteDimensional ℂ B]
    (hr : 0 < r) (ok : S ⊆ Finset.Icc 1 n) (size : 6 ≤ S.card)
    (rank : finrank ℂ B + 3 ≤ S.card) (irr : B.ρ.IsIrreducible) :
    JointOn (fun f : OrderedFace n S => (f.cut r).subtype) B := by
  intro b hb
  by_contra bad
  choose x hx using omitted B b ok (by omega) hb
  let v (i : S) : B × ℂ := (x i,1)
  let F := delta (homogeneous b)
  have zero (i j k : S) : F i j (v k) = 0 ↔ bothEnds n r i j ∈ fixesNegative b (x k) :=
    zero_iff b _ _
  have support (i j k : S) (a : k ≠ i) (c : k ≠ j) : F i j (v k) = 0 :=
    (zero _ _ _).mpr (hx k i j a.symm c.symm)
  have sees (i : S) {p q : S} (h : Gap p q) (a : p ≠ i) (c : q ≠ i) :
      F i p (v i) ≠ 0 ∨ F i q (v i) ≠ 0 := by
    by_contra! t
    apply bad
    apply packet_detect B b ok (by omega) hb hr irr h (x i)
    intro j
    by_cases e : j = i
    · subst j
      exact (fixesNegative b _).mul_mem ((zero _ _ _).mp t.1)
        ((fixesNegative b _).inv_mem ((zero _ _ _).mp t.2))
    exact (fixesNegative b _).mul_mem (hx i j p e a)
      ((fixesNegative b _).inv_mem (hx i j q e c))
  obtain ⟨p,q,g,m⟩ := three_gaps size
  let pair (u : Bool) : S := if u then p else q
  have inj : Function.Injective pair := by
    intro i j
    cases i <;> cases j <;> simp [pair,g.lt.ne,g.lt.ne.symm]
  let I := ↥((Set.range pair)ᶜ)
  let t : I → S := Subtype.val
  have dis (i : I) : p ≠ t i ∧ q ≠ t i :=
    ⟨fun h => i.property ⟨true,h⟩,fun h => i.property ⟨false,h⟩⟩
  have out : ∀ i : I, ∃ y ∉ Set.range t, F (t i) y (v (t i)) ≠ 0 := by
    intro i
    rcases sees (t i) g (dis i).1 (dis i).2 with a|a
    · exact ⟨p,by rintro ⟨k,h⟩; exact (dis k).1 h.symm,a⟩
    exact ⟨q,by rintro ⟨k,h⟩; exact (dis k).2 h.symm,a⟩
  have inside : ∀ i : I, ∃ j, F (t i) (t j) (v (t i)) ≠ 0 := by
    intro i
    obtain ⟨l,u,d,lp,lq,up,uq,li,ui⟩ := m (t i)
    have mem (y : S) (a : y ≠ p) (c : y ≠ q) : y ∈ (Set.range pair)ᶜ := by
      rintro ⟨(_|_),e⟩
      · exact c e.symm
      exact a e.symm
    rcases sees (t i) d li ui with a|a
    · exact ⟨⟨l,mem l lp lq⟩,a⟩
    exact ⟨⟨u,mem u up uq⟩,a⟩
  have bound := strict_family t Subtype.val_injective support (laws ok (homogeneous b) hr)
    p (by rintro ⟨i,e⟩; exact (dis i).1 e.symm) (by simp [v]) out inside
  have card : Fintype.card I = S.card - 2 := by
    unfold I
    rw [Fintype.card_compl_set,Set.card_range_of_injective inj,Fintype.card_bool,Fintype.card_coe]
  rw [card,finrank_prod,finrank_self] at bound
  omega

end Chord

theorem boundary_above_rank {d : ℕ} (hr : 0 < r) (ok : S ⊆ Finset.Icc 1 n)
    (size : 6 ≤ S.card) (rank : d + 3 ≤ S.card) : FaceDetection n r S d := by
  intro B _ dim ss
  apply joint_of_irreducible_bounded (fun f : OrderedFace n S => (f.cut r).subtype) B ss
  intro C _ irr sub
  exact Chord.packet_joint C hr ok size (by omega) irr

end CatLib.Frobenius.External

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 06:54:21 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FacePrimitive

/-! # Two independent directions from removing one endpoint

Cut just before the removed mark. The primitive of the cut and the
primitive omitting the mark both solve the smaller system. The first
does not solve the old system by packet detection. The second is
independent of it modulo the old kernel by the long-diagonal identity.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {n r : ℕ} {S : Finset ℕ}
    {B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S)} [FiniteDimensional ℂ B]
    {β : cocycles₁ B} {x : S → B}
local notation "T" => bothEnds (S := S) n r
local notation "F" => delta (homogeneous β)
local notation "v" => (fun i => (x i,(1 : ℂ)))

local notation "K" => markKernel β

theorem extension_cycle {a p q y m j : S} (ok : S ⊆ Finset.Icc 1 n)
    (pq : CyclicGap p q) (ym : CyclicGap y m) (mj : CyclicGap m j)
    (ord : ∀ k, k = p ∨ k = q →
      (y < m ∧ m < j ∧ j < a ∧ a < k) ∨ (m < j ∧ j < a ∧ a < k ∧ k < y) ∨
      (j < a ∧ a < k ∧ k < y ∧ y < m) ∨ (a < k ∧ k < y ∧ y < m ∧ m < j) ∨
      (k < y ∧ y < m ∧ m < j ∧ j < a)) :
    Extension n r y j a m p q := by
  have facts (k) (hk : k = p ∨ k = q) :
      j ≠ y ∧ j ≠ a ∧ a ≠ m ∧ a ≠ y ∧ k ≠ y ∧ k ≠ j ∧ k ≠ a ∧ k ≠ m := by
    have := ord k hk
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> grind
  have := ym.ne
  have := facts p (.inl rfl)
  have := facts q (.inr rfl)
  have sep (i : S) (hi : i = p ∨ i = q) (k : S) (hk : k ≠ m) : Separated k i y j :=
    ym.sep mj hk (by grind)
  refine ⟨pq,ym.ne.symm,by grind,by grind,by grind,sep,fun i hi => sep i hi a (by grind),?_⟩
  intro H fix ha
  have push (k : S) (hk : k = p ∨ k = q) : T y j * (T m a * (T m k)⁻¹) * (T y j)⁻¹ ∈ H := by
    have t : CyclicFive (T y j) (T m a) (T j k) (T y a) (T m k) := by
      rcases ord k hk with h|h|h|h|h
      · exact circle_five ok (.inl h)
      · exact circle_five ok (.inr (.inl h))
      · exact circle_five ok (.inr (.inr (.inl h)))
      · exact circle_five ok (.inr (.inr (.inr h)))
      rw [both_swap n r j k,both_swap n r m k]
      exact (sorted_five ok h.1 h.2.1 h.2.2.1 h.2.2.2).rot
    exact t.conjugate H (fix _ _ (by grind) (by grind)) (fix _ _ (by grind) (by grind)) ha
      (fix _ _ (by grind) (by grind))
  have h' := H.mul_mem (H.inv_mem (push p (.inl rfl))) (push q (.inr rfl))
  exact (show (T y j * (T m a * (T m p)⁻¹) * (T y j)⁻¹)⁻¹ *
    (T y j * (T m a * (T m q)⁻¹) * (T y j)⁻¹) =
    T y j * packetStep n r p q m * (T y j)⁻¹ by unfold packetStep; group) ▸ h'

theorem extension_around {a p q y m j : S} (ok : S ⊆ Finset.Icc 1 n)
    (ap : a < p) (pq : Gap p q) (qy : q < y) (ym : CyclicGap y m) (mj : CyclicGap m j)
    (ord : (y < m ∧ m < j) ∨ (y < m ∧ j < a) ∨ (m < j ∧ j < a)) :
    Extension n r y j a m p q := by
  have h := pq.lt
  exact extension_cycle ok (.inl pq) ym mj (by grind)

namespace WindowWitness
variable (w : WindowWitness B β x)
include w

/-- A face primitive is not fixed by the full fan at the adjacent mark. -/
theorem fan_obstruction {l y : S} (g : Gap l y) {u : B × ℂ} (nz : u ≠ 0)
    (at_l : ∀ j, F j l u = 0) (at_y : ∀ j, F j y u = 0) : False :=
  nz (w.packet_zero g (by rintro i j (rfl|rfl) <;> [exact at_l i; exact at_y i]))

theorem grow_in {P Q : Set S} (sub : Q ⊆ P) {y j z m p q : S}
    (e : Extension n r y j z m p q) (out : y ∉ Q) (hy : y ∈ P)
    (hz : z ∈ P) (hp : p ∈ P) (hq : q ∈ P) (hit : F y j (v y) ≠ 0)
    {u : B × ℂ} (mem : u ∈ K Q) (no : u ∉ K P)
    (short : F y j u = 0) (long : F y z u = 0)
    (L : Submodule ℂ (B × ℂ)) (lu : u ∈ L) (ly : v y ∈ L) :
    finrank ℂ (K P ⊓ L : Submodule ℂ (B × ℂ)) + 2 ≤ finrank ℂ (K Q ⊓ L : Submodule ℂ (B × ℂ)) := by
  let A := (K P ⊓ L) ⊔ Submodule.span ℂ {u}
  have t : K P ⊓ L < A := lt_iff_le_not_ge.mpr ⟨le_sup_left,fun h =>
    no (show u ∈ K P ⊓ L from (sup_le_iff.mp h).2 (Submodule.subset_span (Set.mem_singleton u))).1⟩
  have s : A < K Q ⊓ L := by
    apply lt_iff_le_not_ge.mpr
    refine ⟨sup_le (fun _ h => ⟨fun i k a b => h.1 i k (sub a) (sub b),h.2⟩)
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ⟨mem,lu⟩)),fun h => ?_⟩
    have mv : v y ∈ K Q := fun i k a b => w.support _ _ _
      (fun f => out (f.symm ▸ a)) (fun f => out (f.symm ▸ b))
    obtain ⟨r,hr,t,ht,eq⟩ := Submodule.mem_sup.mp (h ⟨mv,ly⟩)
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp ht
    have kill (k : S) (hk : k = p ∨ k = q) : F y k (F y j (v y)) = 0 := by
      rw [← eq,map_add,map_smul,short,smul_zero,add_zero,← End.mul_apply,
        (w.rules.touch _ _ _).eq,End.mul_apply,hr.1 y k hy (by grind),map_zero]
    apply e.long_of_kill w.level w.ok w.size w.irr β w.localize w.fail v w.support kill hit
    change F y z (v y) = 0
    rw [← eq,map_add,map_smul,long,hr.1 y z hy hz,smul_zero,add_zero]
  have := Submodule.finrank_lt_finrank_of_lt t
  have := Submodule.finrank_lt_finrank_of_lt s
  omega

theorem grow_by_two {P Q : Set S} (sub : Q ⊆ P) {y j z m p q : S}
    (e : Extension n r y j z m p q) (out : y ∉ Q) (hy : y ∈ P)
    (hz : z ∈ P) (hp : p ∈ P) (hq : q ∈ P) (hit : F y j (v y) ≠ 0)
    {u : B × ℂ} (mem : u ∈ K Q) (no : u ∉ K P)
    (short : F y j u = 0) (long : F y z u = 0) :
    finrank ℂ (K P) + 2 ≤ finrank ℂ (K Q) := by
  have h := w.grow_in sub e out hy hz hp hq hit mem no short long ⊤ trivial trivial
  rwa [inf_top_eq,inf_top_eq] at h

theorem shrink_right (size : 6 ≤ S.card) {a p q l y m j : S} (ap : a < p) (pq : Gap p q)
    (ql : q ≤ l) (ly : Gap l y) (ym : CyclicGap y m) (mj : CyclicGap m j)
    (ord : (y < m ∧ m < j) ∨ (y < m ∧ j < a) ∨ (m < j ∧ j < a)) :
    finrank ℂ (K (Set.Icc a y)) + 2 ≤ finrank ℂ (K (Set.Icc a l)) := by
  have p₁ := pq.lt
  have l₁ := ly.lt
  obtain ⟨z,hz⟩ := w.face_primitive (show a < l by grind) ⟨p,by grind⟩ ⟨y,by grind⟩
  have no : (z,(1 : ℂ)) ∉ K (Set.Icc a y) := by
    intro h
    apply w.fan_obstruction ly (u := (z,1)) (by simp)
    · intro k
      exact hz k l (by grind)
    intro k
    have := ly.out k
    by_cases b : k ≤ a ∨ l ≤ k
    · exact hz k y (.inr (by grind))
    exact h k y (by grind) (by grind)
  apply w.grow_by_two (Set.Icc_subset_Icc le_rfl l₁.le)
    (extension_around w.ok ap pq (ql.trans_lt l₁) ym mj ord)
    (by grind) (by grind) (by grind) (by grind) (by grind) (w.hit_next size ym mj).1
    (fun i k hi hk => hz i k (.inl ⟨hi,hk⟩)) no
  · exact hz _ _ (.inr (by grind))
  exact hz _ _ (.inr (by grind))

end WindowWitness
end CatLib.Frobenius.External.Chord

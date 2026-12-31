/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 03:01:54 +08:00
-/
module
public import CatLib.FusionCategory.Frobenius.ModeFiltration

/-! # Leading modes and logarithmic differentiation

If a logarithmic derivative has only positive modes, multiplying by it
strictly raises the leading priority. Differentiation alone never does.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth.Torus
open Module Filter Topology Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 670000

open Polynomial
variable {ℓ : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
  {x y : ℂ} {u v : Samples} {P Q : ℂ[X]}

  {a b : OrderValue} {A B D : OrderValue → Prop}

structure Leads (κ : ℂ ≃+* PadicAlgCl ℓ) (u : Samples) (x : ℂ) (P : ℂ[X]) : Prop where
  near : Near κ x
  nonzero : P ≠ 0
  rest : u - wave x P ∈ below κ (priority κ x)

theorem leading (h : u ∈ modes κ A) (e : u ≠ 0) :
    ∃ x P, A (priority κ x) ∧ Leads κ u x P := by
  unfold modes at h
  obtain ⟨f,hf,rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp h
  have hn : f.support.Nonempty := by
    by_contra! he
    exact e (by simp only [Finsupp.sum,he,Finset.sum_empty])
  obtain ⟨z,hz,hm⟩ := f.support.exists_max_image (fun i => priority κ i.val) hn
  obtain ⟨P,hP⟩ := wave_of_mem z.property.1.ne (hf z)
  refine ⟨z,P,z.property.2,z.property.1,?_,?_⟩
  · intro he
    exact (Finsupp.mem_support_iff.mp hz) (hP.trans (he ▸ wave_zero _))
  · rw [Finsupp.sum,← Finset.add_sum_erase _ _ hz,← hP,add_sub_cancel_left]
    apply Submodule.sum_mem
    intro w hw
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hw
    apply mem_modes w.property.1 _ (hf w)
    exact lt_of_le_of_ne (hm w mem) fun t =>
      ne (Subtype.ext (w.property.1.priority_eq z.property.1 t))

theorem Leads.not_below (h : Leads κ u x P) : u ∉ below κ (priority κ x) := by
  intro e
  have hw := (below κ (priority κ x)).sub_mem e h.rest
  rw [sub_sub_cancel] at hw
  exact wave_ne h.near.ne h.nonzero (Submodule.disjoint_def.mp
    (modes_disjoint (κ := κ) (x := x) (A := (· < priority κ x)) (lt_irrefl _))
      _ (wave_mem _ _) hw)

theorem Leads.ne (h : Leads κ u x P) : u ≠ 0 :=
  fun e => h.not_below (e.symm ▸ Submodule.zero_mem _)

theorem Leads.upto (h : Leads κ u x P) : u ∈ Torus.upto κ (priority κ x) := by
  have r : u - wave x P ∈ Torus.upto κ (priority κ x) :=
    modes_mono (fun _ t => le_of_lt t) h.rest
  simpa only [sub_add_cancel] using
    Submodule.add_mem _ r (wave_modes h.near (A := (· ≤ priority κ x)) le_rfl P)

theorem Leads.mul (h : Leads κ u x P) (k : Leads κ v y Q) : Leads κ (u*v) (x*y) (P*Q) := by
  refine ⟨h.near.mul k.near,mul_ne_zero h.nonzero k.nonzero,?_⟩
  rw [h.near.priority_mul k.near,← wave_mul,
    show u*v - wave x P * wave y Q = (u-wave x P)*v + wave x P*(v-wave y Q) by ring]
  exact Submodule.add_mem _
    (modes_mul (fun _ _ => add_lt_add_of_lt_of_le) h.rest k.upto)
    (modes_mul (fun _ _ => add_lt_add_of_le_of_lt)
      (wave_modes h.near (A := (· ≤ priority κ x)) le_rfl P) k.rest)

theorem Leads.slope (h : Leads κ u x P) (p : 0 < priority κ x) (s : Slope κ u v) :
    Leads κ v x (next κ x P) :=
  ⟨h.near,next_ne h.near p h.nonzero,slope_mem h.rest (s.sub (wave_slope h.near P))⟩

theorem positive_inj (h : u ∈ positive κ) (p : Slope κ u 0) : u = 0 := by
  by_contra e
  obtain ⟨_,_,t,k⟩ := leading h e
  exact (k.slope t p).ne rfl

theorem positive_regular : positive κ ≤ regular κ := modes_mono (fun _ _ => trivial)

theorem survives {du dv w : Samples}
    (hu : u ∈ regular κ) (hv : v ∈ regular κ) (hw : w ∈ positive κ)
    (eu : u ≠ 0) (ev : v ≠ 0) (ew : w ≠ 0) (su : Slope κ u du) (sv : Slope κ v dv) :
    u*v*w + (u*dv-du*v) ≠ 0 := by
  obtain ⟨x,P,_,a⟩ := leading hu eu
  obtain ⟨y,Q,_,b⟩ := leading hv ev
  obtain ⟨z,R,c,t⟩ := leading hw ew
  have m : u*dv-du*v ∈ upto κ (priority κ x + priority κ y) :=
    Submodule.sub_mem _
      (modes_mul (fun _ _ => add_le_add) a.upto (slope_mem b.upto sv))
      (modes_mul (fun _ _ => add_le_add) (slope_mem a.upto su) b.upto)
  intro e
  apply ((a.mul b).mul t).not_below
  rw [(a.near.mul b.near).priority_mul t.near,a.near.priority_mul b.near,
    eq_neg_of_add_eq_zero_left e]
  exact Submodule.neg_mem _ (modes_mono (fun _ h => lt_of_le_of_lt h (lt_add_of_pos_right _ c)) m)

end CatLib.Frobenius.Growth.Torus

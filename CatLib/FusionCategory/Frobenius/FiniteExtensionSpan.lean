/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 20:30:58 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.QuasiTwists

/-! # Spanning groups for finite extensions

A module stable under quasi-unipotent generators is also stable under their
inverses. The sum of its translates over the finite coset space then
works for the whole group.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Constituent
open External Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

variable {G H V : Type} [Group G] [Group H] [Finite H] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V)

theorem stableSpan_of_kernel (q : G →* H) (L : Submodule ℤ V) (fg : L.FG)
    (full : Submodule.span ℂ (L : Set V) = ⊤)
    (h : ∀ g ∈ q.ker, ∀ v ∈ L, ρ g v ∈ L) : StableSpan ρ := by
  let a (g : G) := (ρ g).restrictScalars ℤ
  let f (i : q.range) := Classical.choose i.property
  have hf (i : q.range) : q (f i) = i.val := Classical.choose_spec i.property
  let M := ⨆ i : q.range, L.map (a (f i))
  have move (g : G) (x : V) (hx : x ∈ L) : ρ g x ∈ M := by
    let i := q.rangeRestrict g
    have e : (f i)⁻¹ * g ∈ q.ker := by
      rw [MonoidHom.mem_ker,map_mul,map_inv,hf]
      exact inv_mul_cancel (q g)
    apply (le_iSup (fun j => L.map (a (f j))) i : _ ≤ M)
    refine ⟨_,h _ e x hx,?_⟩
    change ρ (f i) (ρ _ x) = _
    rw [← End.mul_apply,← map_mul,mul_inv_cancel_left]
  refine ⟨M,Submodule.fg_iSup _ (fun i => fg.map _),top_unique (full.ge.trans
    (Submodule.span_mono ?_)),?_⟩
  · intro x hx
    change x ∈ M
    simpa only [map_one,End.one_apply] using move 1 x hx
  intro g
  change M ≤ M.comap (a g)
  apply iSup_le
  intro i
  rintro _ ⟨x,hx,rfl⟩
  change ρ g (ρ (f i) x) ∈ M
  rw [← End.mul_apply,← map_mul]
  exact move _ _ hx

private theorem stable_inverse {g : G} {L : Submodule ℤ V} (p : QuasiUnipotent ρ g)
    (h : ∀ v ∈ L, ρ g v ∈ L) : ∀ v ∈ L, ρ g⁻¹ v ∈ L := by
  obtain ⟨k,hk,⟨n,e⟩⟩ := p
  have pow (v) (hv : v ∈ L) (m : ℕ) : ρ (g^m) v ∈ L := by
    induction m with
    | zero => simpa only [pow_zero,map_one,End.one_apply]
    | succ m ih => rw [pow_succ',map_mul,End.mul_apply]; exact h _ ih
  let A := ρ (g^k)
  have step (m : ℕ) (x : V) (hx : A x ∈ L) (nil : ((A-1)^m) x = 0) : x ∈ L := by
    induction m generalizing x with
    | zero =>
      rw [pow_zero,End.one_apply] at nil
      rw [nil]; exact L.zero_mem
    | succ m ih =>
      rw [pow_succ,End.mul_apply] at nil
      have mem : A ((A-1) x) ∈ L := by
        rw [LinearMap.sub_apply,End.one_apply,map_sub]
        exact L.sub_mem (pow _ hx k) hx
      have sub := ih _ mem nil
      rw [LinearMap.sub_apply,End.one_apply] at sub
      simpa only [sub_sub_cancel] using L.sub_mem hx sub
  intro v hv
  apply step n
  · change ρ (g^k) (ρ g⁻¹ v) ∈ L
    rw [← End.mul_apply,← map_mul,show g^k = g^(k-1)*g from by rw [← pow_succ,Nat.sub_add_cancel hk],
      mul_inv_cancel_right]
    exact pow v hv _
  · unfold A
    rw [e]; rfl

theorem stable_closure (L : Submodule ℤ V) {s : Set G} (h : ∀ g ∈ s, ∀ v ∈ L, ρ g v ∈ L)
    (p : ∀ g ∈ s, QuasiUnipotent ρ g) :
    ∀ g ∈ Subgroup.closure s, ∀ v ∈ L, ρ g v ∈ L := by
  let P (g : G) := ∀ v ∈ L, ρ g v ∈ L
  have mul (g k) (hg : P g) (hk : P k) : P (g * k) := by
    intro x hx
    rw [map_mul,End.mul_apply]
    exact hg _ (hk _ hx)
  intro g hg
  suffices ∀ k ∈ Subgroup.closure s, P k ∧ P k⁻¹ from (this g hg).1
  intro k hk
  induction hk using Subgroup.closure_induction with
  | mem k hk =>
    have a := h k hk
    exact ⟨a,stable_inverse ρ (p k hk) a⟩
  | one => simp [P]
  | mul x y _ _ a b => rw [mul_inv_rev]; exact ⟨mul _ _ a.1 b.1,mul _ _ b.2 a.2⟩
  | inv x _ a => rw [inv_inv]; exact a.symm

theorem stableSpan_of_quasi_pairs [FiniteDimensional ℂ V] (d : finrank ℂ V = 2)
    (q : G →* H) {s : Set G} (fin : s.Finite) (gen : q.ker ≤ Subgroup.closure s)
    (p : ∀ g ∈ s, QuasiUnipotent ρ g) (pairs : ∀ g ∈ s, ∀ k ∈ s, QuasiUnipotent ρ (g*k)) :
    StableSpan ρ := by
  obtain ⟨L,fg,full,h⟩ := RankTwo.span_of_integral_pairs d (ρ '' s) (fin.image ρ)
    (by rintro _ ⟨g,hg,rfl⟩; exact (p g hg).trace)
    (by rintro _ ⟨g,hg,rfl⟩; exact (p g hg).det_two d)
    (by
      rintro _ ⟨g,hg,rfl⟩ _ ⟨k,hk,rfl⟩
      rw [← map_mul]
      exact (pairs g hg k hk).trace)
  apply stableSpan_of_kernel ρ q L fg full
  exact fun g hg => stable_closure ρ L (fun k hk => h _ ⟨k,hk,rfl⟩) p g (gen hg)

theorem stableSpan_of_periodic_pairs [FiniteDimensional ℂ V] (d : finrank ℂ V = 2)
    (q : G →* H) {s : Set G} (fin : s.Finite) (gen : q.ker ≤ Subgroup.closure s)
    (p : ∀ g ∈ s, Periodic ρ g) (pairs : ∀ g ∈ s, ∀ k ∈ s, Periodic ρ (g*k)) :
    StableSpan ρ :=
  stableSpan_of_quasi_pairs ρ d q fin gen (fun g h => (p g h).quasiUnipotent)
    (fun g h k l => (pairs g h k l).quasiUnipotent)

end CatLib.Frobenius.Constituent

/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 08:49:56 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MarkedInertia.ClusterTurns

/-! # Complex representatives separated in norm with fixed residues
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization.Arrangement.Diagonal
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open CatLib.PlaneConfiguration PathGeometry Travel Topology
open Shrinking Filter
open scoped unitInterval
variable {n : ℕ} {H : Subgroup (Equiv.Perm (Fin n))} {Q : Type} [Group Q]
    {m : ℕ} {V : ValuationSubring ℂ} {k : Type} [Field k]
    {j : k →+* IsLocalRing.ResidueField V}
    {A : Set (Fin n)} {a : Ordered n} {u : Punctured}
    {v : Fin n → k} {s : k}

variable {x y : ℂ} {b d : k}

theorem Reduces.value (r : Reduces j x b) (t : Reduces j x d) : b = d := by
  obtain ⟨u,e,q⟩ := r
  obtain ⟨v,f,p⟩ := t
  exact j.injective (q.symm.trans ((congrArg (IsLocalRing.residue V)
    (show u = v from Subtype.ext (e.trans f.symm))).trans p))

theorem Reduces.nz (r : Reduces j x b) (h : b ≠ 0) : x ≠ 0 := by
  intro e
  exact h (r.value ⟨0,e.symm,(map_zero _).trans (map_zero _).symm⟩)

theorem Reduces.mul (r : Reduces j x b) (t : Reduces j y d) : Reduces j (x*y) (b*d) := by
  obtain ⟨u,rfl,q⟩ := r
  obtain ⟨v,rfl,p⟩ := t
  exact ⟨u*v,rfl,by rw [map_mul,q,p,map_mul]⟩

theorem Reduces.one (j : k →+* IsLocalRing.ResidueField V) : Reduces j 1 1 :=
  ⟨1,rfl,(map_one _).trans (map_one _).symm⟩

open CatLib.Frobenius.External.Companion.Specialization.Witt WittVector
variable {p : ℕ} [Fact p.Prime] [CharP k p] [PerfectRing k p] [Algebra (W p k) ℂ]
  (w : WittPlace p k)

namespace WittPlace

omit [CharP k p] [PerfectRing k p] in
theorem representative (b : k) : Reduces w.j (lift (p := p) b) b := by
  refine ⟨⟨_,w.bounded (teichmuller p b)⟩,rfl,?_⟩
  exact (w.reduces (teichmuller p b)).trans (congrArg w.j (teichmuller_coeff_zero p b))

omit [CharP k p] [PerfectRing k p] in
theorem large (d : ℝ) {b : k} (nz : b ≠ 0) : ∃ x, Reduces w.j x b ∧ d < ‖x‖ := by
  let y := lift (p := p) b
  have pos : 0 < ‖y‖ := norm_pos_iff.mpr ((w.representative _).nz nz)
  obtain ⟨n,hn⟩ := exists_nat_gt (d / ‖y‖)
  let N := n*p+1
  have t : Reduces w.j (N : ℂ) 1 := by
    refine ⟨(N:w.V),by simp,?_⟩
    rw [map_natCast]
    simp [N,w.zero]
  refine ⟨(N : ℂ)*y,by simpa [y] using t.mul (w.representative b),?_⟩
  rw [norm_mul,Complex.norm_natCast,← div_lt_iff₀ pos]
  apply hn.trans_le
  exact_mod_cast (Nat.le_trans (Nat.le_mul_of_pos_right n (Fact.out : p.Prime).pos)
    (Nat.le_succ _))

include w in
omit [CharP k p] [PerfectRing k p] in
theorem separated (C : Cluster A v s) :
    ∃ a : Ordered n, Separated a A 0 ∧ ∀ i, Reduces w.j (a.val i) (v i) := by
  let f := fun i => lift (p := p) (v i)
  let B := ∑ i, ‖f i‖
  have ex (i) : ∃ x : ℂ, Reduces w.j x (v i) ∧
      (i ∈ A → ‖x‖ ≤ B) ∧ (i ∉ A → B < ‖x‖) := by
    by_cases h : i ∈ A
    · exact ⟨f i,w.representative _,fun _ => Finset.single_le_sum
        (f := fun i => ‖f i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ _),fun t => (t h).elim⟩
    obtain ⟨x,r,e⟩ := w.large B (C.away i h)
    exact ⟨x,r,fun m => (h m).elim,fun _ => e⟩
  choose g val le lt using ex
  have inj : Injective g := by
    intro i j eq
    have q : v i = v j := (val i).value (eq.symm ▸ val j)
    by_cases hi : i ∈ A <;> by_cases hj : j ∈ A
    · exact C.inside hi hj q
    · exact ((lt j hj).not_ge (eq ▸ le i hi)).elim
    · exact ((lt i hi).not_ge (eq.symm ▸ le j hj)).elim
    exact C.outside hi hj q
  refine ⟨⟨g,inj⟩,fun i hi j hj => ?_,val⟩
  simpa only [sub_zero] using (le i hi).trans_lt (lt j hj)

end WittPlace

end CatLib.Frobenius.External.Companion.Specialization.Arrangement.Diagonal

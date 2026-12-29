/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:05:32 +08:00
-/
module

public import CatLib.Classification.RankFive.Cubic.Seventh
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! # Label the five simples from the square traces

The five normalized square traces sum to 21. Removing the unit
leaves total 16. The trace gap forces the multiset 3,3,5,5. The
total unscaled dimension separates the two trace-five labels.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.Cubic
open CyclicCubic Finset
open scoped Classical
set_option maxHeartbeats 800000

private theorem pick {I : Type*} (s : Finset I) (q : I → ℝ)
    (small : ∑ i ∈ s, q i < s.card * 5) : ∃ i ∈ s, q i < 5 := by
  by_contra! h
  have b := Finset.sum_le_sum h
  rw [Finset.sum_const,nsmul_eq_mul] at b
  exact small.not_ge b

private theorem label {I : Type*} [Fintype I] (rank : Fintype.card I = 5)
    {w : ℝ} (top : 2 < w) (cubic : w^3 - 2*w^2 - w + 1 = 0)
    (q d : I → ℝ) (o : I) (unit : d o = 1) (qo : q o = 5)
    (ts : ∑ i, q i = 21) (ds : ∑ i, d i ^ 2 = 7*w^2)
    (opts : ∀ i, i ≠ o →
      (q i = 3 ∧ d i = w) ∨ (5 ≤ q i ∧ q i ≠ 7 ∧ (q i = 5 → d i = w^2-w ∨ d i = w^2-1))) :
    ∃ e : Fin 5 ≃ I, e 0 = o ∧ d (e 1) = w^2-1 ∧ d (e 2) = w^2-w ∧
        d (e 3) = w ∧ d (e 4) = w := by
  let s := Finset.univ.erase o
  have hs (i : I) : i ∈ s ↔ i ≠ o := by simp [s]
  have sc : s.card = 4 := by simp [s,card_erase_of_mem,rank]
  have split (f : I → ℝ) : ∑ i ∈ s, f i + f o = ∑ i, f i :=
    sum_erase_add _ _ (mem_univ _)
  have sq := (split q).trans ts
  rw [qo] at sq
  obtain ⟨x,hx,xq⟩ := pick s q (by rw [sc]; norm_num; linarith)
  obtain ⟨qx,dx⟩ := (opts x ((hs x).mp hx)).resolve_right fun h => xq.not_ge h.1
  let t := s.erase x
  have tc : t.card = 3 := by rw [card_erase_of_mem hx,sc]
  have split' (f : I → ℝ) : ∑ i ∈ t, f i + f x = ∑ i ∈ s, f i :=
    sum_erase_add _ _ hx
  obtain ⟨y,hy,yq⟩ := pick t q (by rw [tc]; norm_num; linarith [split' q])
  obtain ⟨qy,dy⟩ := (opts y ((hs y).mp (mem_erase.mp hy).2)).resolve_right fun h => yq.not_ge h.1
  have uc : (t.erase y).card = 2 := by rw [card_erase_of_mem hy,tc]
  obtain ⟨a,b,ab,e⟩ := card_eq_two.mp uc
  have out (i : I) : i = a ∨ i = b ↔ i ≠ y ∧ i ≠ x ∧ i ≠ o := by
    have w : i = a ∨ i = b ↔ i ∈ t.erase y := by simp [e]
    rw [w]
    simp [t,s]
  have total (f : I → ℝ) : f a + f b + f y + f x + f o = ∑ i, f i := by
    rw [← split,← split',← sum_erase_add t f hy,e,sum_pair ab]
  have qsum : q a + q b = 10 := by linarith [total q]
  have qa := opts a ((out a).mp (.inl rfl)).2.2
  have qb := opts b ((out b).mp (.inr rfl)).2.2
  have small : q a = 5 ∧ q b = 5 := by
    rcases qa with ⟨z,_⟩|⟨z,p,_⟩ <;> rcases qb with ⟨u,_⟩|⟨u,v,_⟩
    · linarith
    · exact (v (by linarith)).elim
    · exact (p (by linarith)).elim
    · constructor <;> linarith
  have za := (qa.resolve_left fun h => by linarith [h.1,small.1]).2.2 small.1
  have zb := (qb.resolve_left fun h => by linarith [h.1,small.2]).2.2 small.2
  have dim : d a ^ 2 + d b ^ 2 = (w^2-w)^2 + (w^2-1)^2 := by
    have v := (total (fun i => d i ^ 2)).trans ds
    rw [dx,dy,unit] at v
    linear_combination v - (2*w+2)*cubic
  have lt : (w^2-w)^2 < (w^2-1)^2 := by
    apply pow_lt_pow_left₀ (by linarith) (by nlinarith) (by decide)
  have pair : ∃ z u, d z = w^2-1 ∧ d u = w^2-w ∧ ∀ i, i = a ∨ i = b ↔ i = z ∨ i = u := by
    rcases za with za|za <;> rcases zb with zb|zb <;> rw [za,zb] at dim
    · linarith
    · exact ⟨b,a,zb,za,fun _ => or_comm⟩
    · exact ⟨a,b,za,zb,fun _ => Iff.rfl⟩
    · linarith
  obtain ⟨z,u,dz,du,h⟩ := pair
  let f : Fin 5 → I := ![o,z,u,x,y]
  have sur : Function.Surjective f := by
    intro i
    by_cases v : i = o
    · exact ⟨0,v.symm⟩
    by_cases q : i = x
    · exact ⟨3,q.symm⟩
    by_cases r : i = y
    · exact ⟨4,r.symm⟩
    rcases (h i).mp ((out i).mpr ⟨r,q,v⟩) with e|e
    · exact ⟨1,e.symm⟩
    · exact ⟨2,e.symm⟩
  have bij := (Fintype.bijective_iff_surjective_and_card f).mpr
    ⟨sur,(Fintype.card_fin 5).trans rank.symm⟩
  exact ⟨Equiv.ofBijective f bij,rfl,dz,du,dx,dy⟩


/-- Label the simples using the normalized Perron columns. The two
equal-dimensional labels are left interchangeable. -/
theorem Seventh.labels {O : CyclicCubic.Order} (A : Seventh O)
    {w : Triple} (m : O.Minimal w) (seven : spread w = 7)
    {I : Type*} [Fintype I] (rank : Fintype.card I = 5) (o : I) (x : I → Triple)
    (mem : ∀ i, x i ∈ O.toSubring) (unit : x o = 1) (large : ∀ i, i ≠ o → 2 < x i 0)
    (diag : ∀ i, ∑ a, (x a i)^2 = 7*A.v i) :
    ∃ e : Fin 5 ≃ I, e 0 = o ∧ x (e 1) 0 = A.root 0^2-1 ∧
      x (e 2) 0 = A.root 0^2-A.root 0 ∧ x (e 3) 0 = A.root 0 ∧ x (e 4) 0 = A.root 0 := by
  exact label rank A.top (A.cubic 0) (fun i => squareTrace (x i * A.inverse)) (fun i => x i 0) o
    (by rw [unit]; rfl) (by rw [unit,one_mul,A.inverse_trace])
    (A.sum_squareTrace x diag) (by rw [A.sq,diag]) fun i h => A.simple_options m seven (mem i) (large i h)

end CatLib.RankFive.Cubic

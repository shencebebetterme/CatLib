/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 11:58:10 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CutSplit
public import CatLib.FusionCategory.Frobenius.FramePrimitive
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Finset.Prod

/-! # The base case for the explicit boundary subgroups -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk.Cuts
open ArtinBraid Intervals Sphere BraidPadding ColoredBraid Boundary
open groupCohomology TwistQuotient
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {I : Type*} {n : ℕ} (r : ℕ) (w : Fin n → I) (a : GroupOn n)


variable {r w} {A : Rep.{0} ℂ (Colored r w)} (b : cocycles₁ A) (hr : 0 < r)
local notation "T" => loop r w a

def Pairs : Prop :=
  ∀ (a : GroupOn n) (i j k l : ℕ), 0 < i → i < j → j < k → k < l → l ≤ n →
    ∃ x, loop r w a i k ∈ fixesNegative b x ∧ loop r w a j l ∈ fixesNegative b x

include hr in
theorem four (i j k l : ℕ) (hi : 0 < i) (ij : i < j) (jk : j < k) (kl : k < l) (hl : l ≤ n)
    (test : Pairs b) : TrivialAlong b (moving r w a {i,j,k,l}).subtype := by
  let S : Finset ℕ := {i,j,k,l}
  let E := (S ×ˢ S).filter fun p => p.1 < p.2
  obtain ⟨x,hx,hy⟩ := test a i j k l hi ij jk kl hl
  have aux (D : Finset (ℕ × ℕ)) (hd : D ⊆ E) :
      ∃ y, T i k ∈ fixesNegative b y ∧ T j l ∈ fixesNegative b y ∧
        ∀ p ∈ D, T p.1 p.2 ∈ fixesNegative b y := by
    induction D using Finset.induction_on with
    | empty => exact ⟨x,hx,hy,by simp⟩
    | @insert p D _ ih =>
      obtain ⟨p,q⟩ := p
      have hd' : D ⊆ E := (Finset.subset_insert _ _).trans hd
      obtain ⟨y,hy,hz,hD⟩ := ih hd'
      have h := hd (Finset.mem_insert_self (p,q) D)
      simp only [E,Finset.mem_filter,Finset.mem_product] at h
      by_cases main : (p = i ∧ q = k) ∨ (p = j ∧ q = l)
      · refine ⟨y,hy,hz,?_⟩
        intro t ht
        rcases Finset.mem_insert.mp ht with rfl|ht
        · rcases main with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
          · exact hy
          · exact hz
        · exact hD _ ht
      have c (u v : ℕ) (hu : u ∈ S) (hv : v ∈ S) (uv : u < v) : Commute (T u v) (T p q) := by
        simp only [S,Finset.mem_insert,Finset.mem_singleton] at h hu hv
        have pq : p < q := h.2
        have qn : q ≤ n := by omega
        have vn : v ≤ n := by omega
        by_cases d : v ≤ p
        · exact disjoint_loop r w a uv pq d qn
        by_cases e : q ≤ u
        · exact (disjoint_loop r w a pq uv e vn).symm
        by_cases f : u ≤ p ∧ q ≤ v
        · exact nested_loop r w a uv pq f.1 f.2 vn
        exact (nested_loop r w a pq uv (by omega) (by omega) qn).symm
      obtain ⟨z,hp,hfix⟩ := add_frame b hr (loop_period r w a p q) y
      refine ⟨z,hfix _ hy (c i k (by simp [S]) (by simp [S]) (by omega)),
        hfix _ hz (c j l (by simp [S]) (by simp [S]) (by omega)),?_⟩
      intro t ht
      rcases Finset.mem_insert.mp ht with rfl|ht
      · exact hp
      have e := hd' ht
      simp only [E,Finset.mem_filter,Finset.mem_product] at e
      exact hfix _ (hD _ ht) (c _ _ e.1.1 e.1.2 e.2)
  obtain ⟨z,_,_,hz⟩ := aux E le_rfl
  have fixed : moving r w a S ≤ fixesNegative b z := by
    rw [moving_le]
    exact fun u hu v hv uv => hz (u,v) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu,hv⟩,uv⟩)
  exact ⟨z,fun g => fixed g.property⟩

include hr in
theorem small (hn : 4 ≤ n) (S : Finset ℕ) (ok : S ⊆ Finset.Icc 1 n) (hs : S.card ≤ 4)
    (test : Pairs b) : TrivialAlong b (moving r w a S).subtype := by
  obtain ⟨D,hD,he,hc⟩ := Finset.exists_subsuperset_card_eq ok hs
    (show 4 ≤ (Finset.Icc 1 n).card by rw [Nat.card_Icc]; omega)
  let f := D.orderEmbOfFin hc
  have lo (u : Fin 4) := Finset.mem_Icc.mp (he (D.orderEmbOfFin_mem hc u))
  have h := four a b hr (f 0) (f 1) (f 2) (f 3) (lo 0).1
    (f.strictMono (by decide)) (f.strictMono (by decide)) (f.strictMono (by decide)) (lo 3).2 test
  have eq : D = {f 0,f 1,f 2,f 3} := by
    calc
      D = Finset.univ.image f := (D.image_orderEmbOfFin_univ hc).symm
      _ = _ := by rw [show (Finset.univ : Finset (Fin 4)) = {0,1,2,3} by decide]; simp
  rw [← eq] at h
  have le : moving r w a S ≤ moving r w a D := by
    rw [moving_le]
    exact fun i hi j hj hij => (moving_le r w a D _).mp le_rfl i (hD hi) j (hD hj) hij
  obtain ⟨x,hx⟩ := h
  exact ⟨x,fun g => hx ⟨g.val,le g.property⟩⟩

end CatLib.Frobenius.Disk.Cuts

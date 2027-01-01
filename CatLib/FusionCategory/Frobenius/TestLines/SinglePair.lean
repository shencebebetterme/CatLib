/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 09:32:10 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TestLines.SimpleCollisions
public import CatLib.FusionCategory.Frobenius.MarkedInertia.ValuedClusters

/-! # Normalizing an isolated double point by its own difference
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization.Arrangement.Diagonal.Line
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open IsLocalRing Polynomial
variable {k E l : Type} [Field k] [Field E] [Field l] {U : ValuationSubring E}
    {j : k →+* ResidueField U} {n : ℕ} {v : Fin n → k} {z : Fin n → E}
    {a b : Fin n}

theorem reads_sum (h : ∀ i, Reads j (z i) (v i)) :
    Reads j (∑ i, z i) (∑ i, v i) := by
  choose x e r using h
  refine ⟨∑ i, x i,?_,?_⟩
  · change U.subtype (∑ i, x i) = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => e i
  rw [map_sum,map_sum]
  exact Finset.sum_congr rfl fun i _ => r i

def resolve (v : Fin n → k) (a b i : Fin n) : k :=
  if i = a then 1 else v i - v b

theorem pair_cluster (h : SimpleCollisions v) (ne : a ≠ b) (col : v a = v b) :
    Cluster {a,b} (resolve v a b) (∑ i, v i) := by
  have H := h ⟨(a,b),ne⟩ col
  have uniq (i) (m : i ∉ ({a,b} : Set (Fin n))) (t) (e : v i = v t) : i = t := by
    by_contra d
    rcases H.2 ⟨(i,t),d⟩ e with p|p
    · exact m (Or.inl p.1)
    exact m (Or.inr p.1)
  refine ⟨?_,?_,?_,H.1⟩
  · rintro _ (rfl|rfl) _ (rfl|rfl) <;> simp [resolve,ne,ne.symm]
  · intro i mi t mt e
    have bi : i ≠ a := fun u => mi (Or.inl u)
    have bt : t ≠ a := fun u => mt (Or.inl u)
    simp only [resolve,bi,bt,ite_false] at e
    exact uniq i mi t (sub_left_inj.mp e)
  intro i mi e
  have bi : i ≠ a := fun u => mi (Or.inl u)
  simp only [resolve,bi,ite_false] at e
  exact mi (Or.inr (uniq i mi b (sub_eq_zero.mp e)))


def HasShape (j : k →+* ResidueField U) (z : Fin n → E) : Prop :=
  ∃ Z c d, Scaled j z Z c ∧ Shape k Z c d

theorem double_point (h : SimpleCollisions v) (ne : a ≠ b) (col : v a = v b)
    (e : Injective z) (read : ∀ i, Reads j (z i) (v i)) : HasShape j z := by
  have C := pair_cluster h ne col
  have nz := sub_ne_zero.mpr (mt (@e a b) ne)
  refine ⟨_,_,_,Scaled.cluster (y₀ := z b) C nz ?_ ?_ ?_ (reads_sum read),
    Shape.cluster (e := ⟨(a,b),ne⟩) C (by rw [vanishing_iff]; exact ⟨Or.inl rfl,Or.inr rfl⟩)⟩
  · simpa only [col,sub_self] using (read a).sub (read b)
  · rintro i (rfl|rfl)
    · simpa [resolve,div_self nz] using Reads.one j
    simpa [resolve,ne.symm] using Reads.zero j
  intro i m
  have u : i ≠ a := fun f => m (Or.inl f)
  simpa only [resolve,u,ite_false] using (read i).sub (read b)

end CatLib.Frobenius.External.Companion.Specialization.Arrangement.Diagonal.Line

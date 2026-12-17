/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 22:53:11 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ResidualCommute
public import CatLib.FusionCategory.Frobenius.BoundaryRank

/-! # Five-endpoint relations inside an ordered moving subgroup -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External
open ArtinBraid Sphere Disk Disk.Cuts Disk.Intervals Boundary groupCohomology TwistQuotient
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {n r : ℕ} {S : Finset ℕ}
local notation "P" => orderedMoving (n := n) r 1 S

namespace Chord

def edge (n r : ℕ) (i j : S) : orderedMoving (n := n) r 1 S :=
  if h : i < j then cutInterval n r S ⟨(i,j),i.property,j.property,h⟩ else 1

theorem edge_val (n r : ℕ) {i j : S} (e : i < j) : (edge n r i j).val =
    reorder r 1 (projection r _ (between n i j)) := by rw [edge,dite_eq_left e]; rfl

private theorem relation {i j k l m : ℕ} (a : i < j) (b : j < k) (c : k < l)
    (d : l < m) (e : m ≤ n) :
    Commute ((between n i k)⁻¹ * between n i l * (between n j l)⁻¹ * between n j k)
      (between n j l * (between n j m)⁻¹ * between n k m * (between n k l)⁻¹) := by
  apply show ∀ {x y : (endpointPerm n).ker}, Commute x.val y.val → Commute x y from
    fun {_ _} h => Subtype.ext h.eq
  simp only [Subgroup.coe_mul,Subgroup.coe_inv]
  repeat rw [between_val (by omega) (by omega)]
  have h := residual_commute (strand_artin n) i (j-i) (k-j) (l-k) (m-l) (by omega)
  rw [show i+(j-i) = j by omega,show j+(k-j) = k by omega,
    show j-i+(k-j) = k-i by omega,show k-i+(l-k) = l-i by omega,
    show k-j+(l-k) = l-j by omega,show l-j+(m-l) = m-j by omega,
    show l-k+(m-l) = m-k by omega] at h
  exact h

variable (ok : S ⊆ Finset.Icc 1 n)
include ok

theorem five {i j k l m : S} (a : i < j) (b : j < k) (c : k < l) (d : l < m) :
    Commute ((edge n r i k)⁻¹ * edge n r i l * (edge n r j l)⁻¹ * edge n r j k)
      (edge n r j l * (edge n r j m)⁻¹ * edge n r k m * (edge n r k l)⁻¹) := by
  apply show ∀ {x y : P}, Commute x.val y.val → Commute x y from fun {_ _} h => Subtype.ext h.eq
  simp only [Subgroup.coe_mul,Subgroup.coe_inv,edge_val n r (a.trans b),
    edge_val n r (a.trans (b.trans c)),edge_val n r (b.trans c),edge_val n r b,
    edge_val n r (b.trans (c.trans d)),edge_val n r (c.trans d),edge_val n r c]
  simpa only [map_mul,map_inv] using
    ((relation (i := i.val) (j := j.val) (k := k.val) (l := l.val) (m := m.val) a b c d
      (Finset.mem_Icc.mp (ok m.property)).2).map (projection r _)).map (reorder r 1)

theorem separate {i j k l : S} (a : i < j) (b : k < l) (o : j ≤ k ∨ (i ≤ k ∧ l ≤ j)) :
    Commute (edge n r i j) (edge n r k l) := by
  have c : Commute (between n i j) (between n k l) := by
    apply show ∀ {x y : (endpointPerm n).ker}, Commute x.val y.val → Commute x y from
      fun {_ _} h => Subtype.ext h.eq
    have h := (Finset.mem_Icc.mp (ok j.property)).2
    have g := (Finset.mem_Icc.mp (ok l.property)).2
    rw [between_val a h,between_val b g]
    change i.val < j.val at a
    change k.val < l.val at b
    change j.val ≤ k.val ∨ (i.val ≤ k.val ∧ l.val ≤ j.val) at o
    rcases o with t|t
    · exact disjoint (strand_artin n) _ _ _ _ (by omega) (by omega)
    exact nested (strand_artin n) _ _ _ _ (by omega) t.1 (by omega)
  apply show ∀ {x y : P}, Commute x.val y.val → Commute x y from fun {_ _} h => Subtype.ext h.eq
  rw [edge_val _ _ a,edge_val _ _ b]
  exact (c.map (projection r _)).map (reorder r 1)

end Chord

end CatLib.Frobenius.External

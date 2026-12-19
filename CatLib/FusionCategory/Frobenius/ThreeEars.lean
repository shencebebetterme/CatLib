/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 11:10:21 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ThreeCutWalks

/-! # Three explicit noncrossing cuts for the remaining ordered tests -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.PathGeometry
open External Disk.Cuts
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {S : Finset ℕ} {n r : ℕ}

/-- A corner of the polygon where three disjoint pairs of successive
packets have been combined. Both smaller intervals lie inside the first. -/
structure Corner (S : Finset ℕ) where
  mark : Fin 3 ↪ S
  a : Fin 3 → S
  b : Fin 3 → S
  proper : ∀ k, Proper S (a k) (b k)
  large : ∀ k, S.erase (mark k).val ⊆ inner S (a k) (b k) ∨
    S.erase (mark k).val ⊆ outer S (a k) (b k)
  nested : ∀ k, a 0 ≤ a k ∧ b k ≤ b 0
  separate : b 1 = a 2

private theorem proper_of_witness {a b p q : S}
    (ap : a < p) (pb : p < b) (out : q < a ∨ b < q) :
    Proper S a b := by
  refine ⟨a.property,b.property,lt_trans ap pb,Finset.card_lt_card
    ⟨inner_le _ _ _,fun h => ?_⟩,Finset.card_lt_card ⟨outer_le _ _ _,fun h => ?_⟩⟩
  · obtain ⟨lo,hi⟩ := (Finset.mem_filter.mp (h q.property)).2
    exact out.elim (not_lt_of_ge lo) (not_lt_of_ge hi)
  · exact (Finset.mem_filter.mp (h p.property)).2.elim (not_le_of_gt ap) (not_le_of_gt pb)

/-- Numbering the marks from zero, take [1,last], [1,3] and [3,5].
They cut off marks 0, 2 and 4 respectively, including when there are
exactly six marks and the last index is 5. -/
theorem corner_exists (size : 6 ≤ S.card) : Nonempty (Corner S) := by
  let e := S.orderIsoOfFin rfl
  let a : Fin 3 → Fin S.card := ![⟨1,by omega⟩,⟨1,by omega⟩,⟨3,by omega⟩]
  let b : Fin 3 → Fin S.card := ![⟨S.card-1,by omega⟩,⟨3,by omega⟩,⟨5,by omega⟩]
  let m (k : Fin 3) : Fin S.card := ⟨2*k.val,by omega⟩
  let t : Fin 3 ↪ S := ⟨e ∘ m, e.injective.comp (by
    intro i j h
    have : 2*i.val = 2*j.val := congrArg Fin.val h
    omega)⟩
  refine ⟨⟨t,e ∘ a,e ∘ b,?_,?_,?_,rfl⟩⟩
  · intro k
    have ex : ∃ p q : Fin S.card, a k < p ∧ p < b k ∧ (q < a k ∨ b k < q) := by
      refine ⟨⟨(a k).val + 1,?_⟩,⟨0,by omega⟩,?_,?_,Or.inl ?_⟩ <;>
        fin_cases k <;> simp [a,b,Fin.lt_def] <;> omega
    obtain ⟨p,q,h,g,l⟩ := ex
    exact proper_of_witness (e.strictMono h) (e.strictMono g)
      (l.imp (fun r => e.strictMono r) (fun r => e.strictMono r))
  · intro k
    have erase {u : ℕ} (h : u ∈ S.erase (t k).val) :
        ∃ i : Fin S.card, (e i).val = u ∧ i ≠ m k := by
      obtain ⟨ne,mem⟩ := Finset.mem_erase.mp h
      obtain ⟨i,hi⟩ := e.surjective ⟨u,mem⟩
      exact ⟨i,congrArg Subtype.val hi,fun eq => ne (congrArg Subtype.val
        (hi.symm.trans (congrArg e eq)))⟩
    by_cases h : k = 0
    · left
      intro u hu
      obtain ⟨i,rfl,ne⟩ := erase hu
      refine Finset.mem_filter.mpr ⟨(e i).property,e.monotone ?_,e.monotone ?_⟩ <;>
        subst k <;> simp [m,a,b,Fin.le_def,Fin.ext_iff] at ne ⊢ <;> omega
    right
    intro u hu
    obtain ⟨i,rfl,ne⟩ := erase hu
    have alt : i ≤ a k ∨ b k ≤ i := by
      fin_cases k <;> simp [m,a,b,Fin.le_def,Fin.ext_iff] at ne h ⊢ <;> omega
    exact Finset.mem_filter.mpr ⟨(e i).property,alt.imp (fun r => e.monotone r)
      (fun r => e.monotone r)⟩
  · intro k
    refine ⟨e.monotone ?_,e.monotone ?_⟩ <;> fin_cases k <;>
      simp [a,b,Fin.le_def] <;> omega


def Corner.face (c : Corner S) (ok : S ⊆ Finset.Icc 1 n) (k : Fin 3) :
    OrderedFace n S :=
  ⟨1,S,c.a k,c.b k,ok,rfl,c.proper k⟩

theorem Corner.contains (c : Corner S) (ok : S ⊆ Finset.Icc 1 n) (k : Fin 3)
    (i j : S) (ij : i < j) (hi : i ≠ c.mark k) (hj : j ≠ c.mark k) :
    Chord.edge n r i j ∈ (c.face ok k).cut r := by
  have mem (x : S) (hx : x ≠ c.mark k) : x.val ∈ S.erase (c.mark k).val :=
    Finset.mem_erase.mpr ⟨fun e => hx (Subtype.ext e),x.property⟩
  change (Chord.edge n r i j).val ∈ orderedMoving r 1 (inner S (c.a k) (c.b k)) ⊔
    orderedMoving r 1 (outer S (c.a k) (c.b k))
  rw [Chord.edge_val n r ij]
  rcases c.large k with h|h
  · apply (le_sup_left : orderedMoving (n := n) r 1 (inner S (c.a k) (c.b k)) ≤ _)
    exact Subgroup.subset_closure ⟨_,h (mem i hi),_,h (mem j hj),ij,rfl⟩
  apply (le_sup_right : orderedMoving (n := n) r 1 (outer S (c.a k) (c.b k)) ≤ _)
  exact Subgroup.subset_closure ⟨_,h (mem i hi),_,h (mem j hj),ij,rfl⟩

/-- The three algebraic face groups already generate, prior to making
any geometric or cohomological assumptions. -/
theorem Corner.generate (c : Corner S) (ok : S ⊆ Finset.Icc 1 n) (r : ℕ) :
    (⨆ k, (c.face ok k).cut r) = ⊤ := by
  let K := ⨆ k, (c.face ok k).cut r
  let P := orderedMoving (n := n) r 1 S
  have le : P ≤ K.map P.subtype := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨a,ha,b,hb,ab,rfl⟩
    let i : S := ⟨a,ha⟩
    let j : S := ⟨b,hb⟩
    obtain ⟨k,hi,hj⟩ := avoid_pair c.mark i j
    exact ⟨Chord.edge n r i j,(le_iSup (fun k => (c.face ok k).cut r) k)
      (c.contains ok k i j ab hi hj),Chord.edge_val n r (show i < j from ab)⟩
  apply top_unique
  intro x _
  obtain ⟨y,hy,e⟩ := le x.property
  exact (show y = x from Subtype.ext e) ▸ hy

end CatLib.Frobenius.PathGeometry

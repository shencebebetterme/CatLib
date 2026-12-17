/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 12:12:03 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CutSlices
public import CatLib.FusionCategory.Frobenius.ListTwist

/-! # Reconstructing the ordered disk words from a set of cuts -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk.Slots
open CategoryTheory MonoidalCategory ColoredBraid
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {I C : Type*} [Category* C] [MonoidalCategory C] (F : I → C) {n : ℕ}

/-- Lengths and widths count original strands. -/
def points : ℕ → List ℕ → Finset ℕ
  | k, [] => {k}
  | k, d::ds => insert k (points (k+d) ds)

theorem base_mem (k : ℕ) (ds : List ℕ) : k ∈ points k ds := by
  cases ds <;> simp [points]

theorem widths_card (S : Finset ℕ) (last : n ∈ S) (le : ∀ i ∈ S, i ≤ n) :
    ∃ (k : ℕ) (ds : List ℕ), ds.sum + k = n ∧ points k ds = S ∧ ds.length + 1 = S.card := by
  induction S using Finset.induction_on_min with
  | empty => simp at last
  | insert a S lt ih =>
    rcases S.eq_empty_or_nonempty with rfl|⟨u,hu⟩
    · simp only [Finset.mem_insert,Finset.notMem_empty,or_false] at last
      exact ⟨a,[],by simp [last],rfl,by simp⟩
    have hn : n ∈ S := (Finset.mem_insert.mp last).resolve_left
      (by have := lt u hu; have := le _ (Finset.mem_insert_of_mem hu); omega)
    obtain ⟨k,ds,eq,rfl,hcard⟩ := ih hn (fun i hi => le i (Finset.mem_insert_of_mem hi))
    have ha := lt k (base_mem k ds)
    refine ⟨a,(k-a)::ds,by rw [List.sum_cons]; omega,?_,?_⟩
    · rw [points,Nat.add_sub_of_le ha.le]
    · rw [List.length_cons,Finset.card_insert_of_notMem (fun h => (lt a h).false),hcard]

theorem widths (S : Finset ℕ) (last : n ∈ S) (le : ∀ i ∈ S, i ≤ n) :
    ∃ (k : ℕ) (ds : List ℕ), ds.sum + k = n ∧ points k ds = S := by
  obtain ⟨k,ds,e,h,_⟩ := widths_card S last le
  exact ⟨k,ds,e,h⟩

abbrev Packet (I : Type*) := Σ n, Fin n → I

def label (u : Packet I) : C := word F u.2

def single (u : Packet I) : Layout F (label F u) := ⟨u.1,u.2,𝟙 _⟩

def flatten : List (Packet I) → Packet I
  | [] => ⟨0,Fin.elim0⟩
  | u::w => ⟨(flatten w).1+u.1,concat (flatten w).2 u.2⟩

theorem flatten_exists (ds : List ℕ) (w : Fin ds.sum → I) :
    ∃ packets : List (Packet I), packets.map Sigma.fst = ds ∧ flatten packets = ⟨_,w⟩ := by
  induction ds with
  | nil => exact ⟨[],rfl,congrArg (Sigma.mk 0) (funext fun i => Fin.elim0 i)⟩
  | cons d ds ih =>
    have aux {n : ℕ} (h : n = ds.sum + d) (z : Fin n → I) :
        ∃ packets : List (Packet I), packets.map Sigma.fst = d::ds ∧ flatten packets = ⟨_,z⟩ := by
      subst n
      obtain ⟨v,u,rfl⟩ := Cuts.split_word z
      obtain ⟨q,hq,hv⟩ := ih v
      exact ⟨⟨d,u⟩::q,by rw [List.map_cons,hq],by rw [flatten,hv]⟩
    exact aux (by rw [List.sum_cons,Nat.add_comm]) w

def pack (l : List (Packet I)) := assemble (label F) (single F) l

theorem pack_iso (l : List (Packet I)) : IsIso (pack F l).map :=
  assemble_iso _ _ (fun x => inferInstanceAs (IsIso (𝟙 (word F x.2)))) _

theorem pack_flat (l : List (Packet I)) :
    (⟨(pack F l).size,(pack F l).colors⟩ : Packet I) = flatten l := by
  induction l with
  | nil => rfl
  | cons u l ih =>
    exact congrArg (fun v : Packet I => (⟨v.1+u.1,concat v.2 u.2⟩ : Packet I)) ih

theorem pack_size (l : List (Packet I)) :
    (pack F l).size = (l.map Sigma.fst).sum := by
  induction l with
  | nil => rfl
  | cons u l ih =>
    change (pack F l).size + u.1 = _
    rw [List.map_cons,List.sum_cons,ih,Nat.add_comm]

theorem partition_card (w : Fin n → I) (S : Finset ℕ) (last : n ∈ S) (le : ∀ i ∈ S, i ≤ n) :
    ∃ (k : ℕ) (e : Fin k → I) (l : List (Packet I)),
      points k (l.map Sigma.fst) = S ∧ l.length + 1 = S.card ∧
      (⟨(pack F l).size+k,concat (pack F l).colors e⟩ : Packet I) = ⟨_,w⟩ := by
  obtain ⟨k,ds,rfl,rfl,hcard⟩ := widths_card S last le
  obtain ⟨u,e,rfl⟩ := Cuts.split_word w
  obtain ⟨l,h,hf⟩ := flatten_exists ds u
  exact ⟨k,e,l,by rw [h],by rw [← List.length_map (f := Sigma.fst),h,hcard],congrArg
    (fun v : Packet I => (⟨v.1+k,concat v.2 e⟩ : Packet I)) ((pack_flat F l).trans hf)⟩

theorem partition (w : Fin n → I) (S : Finset ℕ) (last : n ∈ S) (le : ∀ i ∈ S, i ≤ n) :
    ∃ (k : ℕ) (e : Fin k → I) (l : List (Packet I)),
      points k (l.map Sigma.fst) = S ∧
      (⟨(pack F l).size+k,concat (pack F l).colors e⟩ : Packet I) = ⟨_,w⟩ := by
  obtain ⟨k,e,l,h,_,eq⟩ := partition_card F w S last le
  exact ⟨k,e,l,h,eq⟩

theorem mem_points (l : List (Packet I)) (k i : ℕ) :
    i ∈ points k (l.map Sigma.fst) ↔
      ∃ u v, l = u ++ v ∧ k + (pack F u).size = i := by
  induction l generalizing k with
  | nil =>
    constructor
    · intro h
      rw [List.map_nil,points,Finset.mem_singleton] at h
      exact ⟨[],[],rfl,h.symm⟩
    · rintro ⟨u,v,he,h⟩
      obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp he.symm
      rw [List.map_nil,points,Finset.mem_singleton]
      exact h.symm
  | cons x l ih =>
    rw [List.map_cons,points,Finset.mem_insert,ih]
    constructor
    · rintro (rfl|⟨u,v,rfl,he⟩)
      · exact ⟨[],x::l,rfl,by rw [pack_size]; simp⟩
      · refine ⟨x::u,v,rfl,?_⟩
        change k + ((pack F u).size + x.1) = i
        omega
    · rintro ⟨_|⟨y,u⟩,v,h,he⟩
      · left
        rw [pack_size] at he
        simpa using he.symm
      · obtain ⟨rfl,rfl⟩ := List.cons.inj h
        change k + ((pack F u).size + x.1) = i at he
        exact .inr ⟨u,v,rfl,by omega⟩

theorem mem_points_iff (l : List (Packet I)) (k i : ℕ) :
    i ∈ points k (l.map Sigma.fst) ↔
      ∃ j, Offset (label F) (single F) l j ∧ k+j = i := by
  rw [mem_points F]
  constructor
  · rintro ⟨u,v,rfl,rfl⟩
    exact ⟨_,⟨u,v,rfl,rfl⟩,rfl⟩
  · rintro ⟨j,⟨u,v,rfl,rfl⟩,rfl⟩
    exact ⟨u,v,rfl,rfl⟩

end CatLib.Frobenius.Disk.Slots

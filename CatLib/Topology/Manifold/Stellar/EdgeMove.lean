/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Data.Set.NAry
public import Mathlib.Logic.Relation

@[expose] public section
/-! # Stellar subdivisions of edges of finite complexes with carriers -/

open Set

namespace CatLib.FusionCategory.Stellar

variable {U V : Type*} [DecidableEq U] [DecidableEq V]

/-- A finite complex: a finite down-closed family of finite sets which contains the empty set. -/
structure IsComplex (A : Set (Finset U)) : Prop where
  /-- There are finitely many members. -/
  finite : A.Finite
  /-- The empty set is a member. -/
  empty_mem : ∅ ∈ A
  /-- Subsets of members are members. -/
  mono : ∀ {s t : Finset U}, s ∈ A → t ⊆ s → t ∈ A

/-- The vertices occurring in a family of finite sets. -/
def verts (A : Set (Finset U)) : Set U := {x | ∃ s ∈ A, x ∈ s}

/-- The complex of all subsets of a finite set. -/
def full (s : Finset U) : Set (Finset U) := {t | t ⊆ s}

/-- The complex of all proper subsets of a finite set. -/
def boundary (s : Finset U) : Set (Finset U) := {t | t ⊂ s}

/-- The join of two families: all unions of a member of one with a member of the other. -/
def join (X Y : Set (Finset U)) : Set (Finset U) := image2 (· ∪ ·) X Y

/-- The stellar subdivision of the edge `uv` at the new vertex `w`. -/
def starEdge (u v w : U) (A : Set (Finset U)) : Set (Finset U) :=
  {s | ¬ {u, v} ⊆ s ∧ (if w ∈ s then s.erase w ∪ {u, v} else s) ∈ A}

/-- A family is carried when the carriers of each member have their union in the base. -/
def Carried (car : U → Finset V) (K : Set (Finset V)) (A : Set (Finset U)) : Prop :=
  ∀ s ∈ A, s.biUnion car ∈ K

section Join

variable {X X' Y Y' Z : Set (Finset U)} {s t : Finset U} {x : U}

omit [DecidableEq U] in
theorem mem_full : t ∈ full s ↔ t ⊆ s := Iff.rfl

omit [DecidableEq U] in
theorem mem_boundary : t ∈ boundary s ↔ t ⊂ s := Iff.rfl

theorem union_mem_join (hs : s ∈ X) (ht : t ∈ Y) : s ∪ t ∈ join X Y := mem_image2_of_mem hs ht

theorem join_assoc : join (join X Y) Z = join X (join Y Z) :=
  image2_assoc fun a b c => Finset.union_assoc a b c

theorem join_comm : join X Y = join Y X :=
  image2_comm fun a b => Finset.union_comm a b

theorem join_left_comm : join X (join Y Z) = join Y (join X Z) :=
  image2_left_comm fun a b c => Finset.union_left_comm a b c

theorem join_union_left : join (X ∪ X') Y = join X Y ∪ join X' Y := image2_union_left

theorem join_union_right : join X (Y ∪ Y') = join X Y ∪ join X Y' := image2_union_right

theorem full_join_full : join (full s) (full t) = full (s ∪ t) := by
  ext a
  constructor
  · rintro ⟨b, hb, c, hc, rfl⟩
    exact Finset.union_subset_union hb hc
  · intro ha
    refine ⟨a ∩ s, Finset.inter_subset_right, a ∩ t, Finset.inter_subset_right, ?_⟩
    change a ∩ s ∪ a ∩ t = a
    rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left]
    exact ha

theorem boundary_pair {u v : U} (h : u ≠ v) : boundary {u, v} = full {u} ∪ full {v} := by
  ext t
  simp only [mem_union, mem_full, mem_boundary, Finset.ssubset_iff_subset_ne]
  constructor
  · rintro ⟨ht, hne⟩
    by_contra hc
    rw [not_or, Finset.not_subset, Finset.not_subset] at hc
    obtain ⟨⟨a, ha, hau⟩, b, hb, hbv⟩ := hc
    have := ht ha
    have := ht hb
    refine hne (ht.antisymm fun x hx => ?_)
    simp only [Finset.mem_insert, Finset.mem_singleton] at *
    grind
  · rintro (ht | ht) <;> refine ⟨ht.trans (by simp), ?_⟩ <;> rintro rfl
    · exact h (Finset.mem_singleton.1 (ht (by simp : v ∈ ({u, v} : Finset U)))).symm
    · exact h (Finset.mem_singleton.1 (ht (by simp : u ∈ ({u, v} : Finset U))))

omit [DecidableEq U] in
theorem notMem_of_notMem_verts (h : x ∉ verts X) (hs : s ∈ X) : x ∉ s := fun hx => h ⟨s, hs, hx⟩

omit [DecidableEq U] in
theorem verts_union : verts (X ∪ Y) = verts X ∪ verts Y := by
  ext x
  simp [verts, or_and_right, exists_or]

omit [DecidableEq U] in
theorem verts_full : verts (full s) = ↑s := by
  ext x
  exact ⟨fun ⟨t, ht, hx⟩ => ht hx, fun hx => ⟨s, mem_full.2 (Finset.Subset.refl s), hx⟩⟩

omit [DecidableEq U] in
theorem verts_boundary_subset : verts (boundary s) ⊆ ↑s :=
  fun _ ⟨_, ht, hx⟩ => (mem_boundary.1 ht).1 hx

theorem verts_join_subset : verts (join X Y) ⊆ verts X ∪ verts Y := by
  rintro x ⟨_, ⟨a, ha, b, hb, rfl⟩, hx⟩
  exact (Finset.mem_union.1 hx).imp (fun h => ⟨a, ha, h⟩) fun h => ⟨b, hb, h⟩

omit [DecidableEq U] in
theorem finite_verts (h : X.Finite) : (verts X).Finite :=
  (h.biUnion fun s _ => s.finite_toSet).subset fun _ ⟨_, hs, hx⟩ => mem_biUnion hs hx

/-- Membership in a cone with a new apex. -/
theorem mem_join_full_singleton {r : U} (hr : r ∉ verts X) :
    s ∈ join (full {r}) X ↔ s.erase r ∈ X := by
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    convert hb using 1
    ext x
    have : x ∈ a → x = r := fun h => Finset.mem_singleton.1 (ha h)
    have : x = r → x ∉ b := fun h => h ▸ notMem_of_notMem_verts hr hb
    simp only [Finset.mem_erase, Finset.mem_union]
    tauto
  · intro h
    by_cases hs : r ∈ s
    · exact ⟨{r}, mem_full.2 (Finset.Subset.refl _), s.erase r, h,
        (Finset.union_comm _ _).trans (by simp [Finset.union_singleton, Finset.insert_erase hs])⟩
    · rw [Finset.erase_eq_of_notMem hs] at h
      exact ⟨∅, Finset.empty_subset _, s, h, Finset.empty_union s⟩

omit [DecidableEq U] in
theorem IsComplex.union (hX : IsComplex X) (hY : IsComplex Y) : IsComplex (X ∪ Y) where
  finite := hX.finite.union hY.finite
  empty_mem := Or.inl hX.empty_mem
  mono hs hts := hs.imp (hX.mono · hts) (hY.mono · hts)

theorem IsComplex.join (hX : IsComplex X) (hY : IsComplex Y) : IsComplex (Stellar.join X Y) where
  finite := ((Set.Finite.prod hX.finite hY.finite).image fun p => p.1 ∪ p.2).subset
    fun _ ⟨a, ha, b, hb, h⟩ => ⟨(a, b), ⟨ha, hb⟩, h⟩
  empty_mem := ⟨∅, hX.empty_mem, ∅, hY.empty_mem, Finset.empty_union _⟩
  mono {s t} hs hts := by
    obtain ⟨a, ha, b, hb, rfl⟩ := hs
    refine ⟨t ∩ a, hX.mono ha Finset.inter_subset_right, t ∩ b,
      hY.mono hb Finset.inter_subset_right, ?_⟩
    change t ∩ a ∪ t ∩ b = t
    rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left]
    exact hts

omit [DecidableEq U] in
theorem isComplex_full : IsComplex (full s) where
  finite := s.powerset.finite_toSet.subset fun _ ht => Finset.mem_powerset.2 ht
  empty_mem := Finset.empty_subset s
  mono ht hts := hts.trans ht

omit [DecidableEq U] in
theorem isComplex_boundary (h : s.Nonempty) : IsComplex (boundary s) where
  finite := s.powerset.finite_toSet.subset fun _ ht => Finset.mem_powerset.2 (mem_boundary.1 ht).1
  empty_mem := Finset.empty_ssubset.2 h
  mono ht hts := lt_of_le_of_lt hts ht

end Join

section Star

variable {u v w : U} {A B Y : Set (Finset U)}

theorem starEdge_union : starEdge u v w (A ∪ B) = starEdge u v w A ∪ starEdge u v w B := by
  ext s
  simp only [starEdge, mem_ofPred_eq, mem_union, and_or_left]

/-- Starring does not change a family avoiding the edge. -/
theorem starEdge_eq_self (hA : ∀ s ∈ A, ¬ {u, v} ⊆ s) (hw : w ∉ verts A) :
    starEdge u v w A = A := by
  ext s
  constructor
  · rintro ⟨-, hs⟩
    by_cases hws : w ∈ s
    · exact absurd Finset.subset_union_right (hA _ (by rwa [ite_eq_left hws] at hs))
    · rwa [ite_eq_right hws] at hs
  · exact fun hs => ⟨hA s hs, by rwa [ite_eq_right (notMem_of_notMem_verts hw hs)]⟩

/-- Starring the edge in the star of that edge. -/
theorem starEdge_full_join (hwu : w ≠ u) (hwv : w ≠ v) (hu : u ∉ verts Y) (hv : v ∉ verts Y)
    (hw : w ∉ verts Y) :
    starEdge u v w (join (full {u, v}) Y) = join (full {w}) (join (boundary {u, v}) Y) := by
  have hwB : w ∉ verts (join (boundary {u, v}) Y) := fun h => (verts_join_subset h).elim
    (fun h => by simpa [hwu, hwv] using verts_boundary_subset h) hw
  ext s
  rw [mem_join_full_singleton hwB]
  constructor
  · rintro ⟨hns, hs⟩
    obtain ⟨a, ha, b, hb, hab⟩ := hs
    have hub := notMem_of_notMem_verts hu hb
    have hvb := notMem_of_notMem_verts hv hb
    have hwb := notMem_of_notMem_verts hw hb
    refine ⟨s.erase w ∩ {u, v}, Finset.ssubset_iff_subset_ne.2 ⟨Finset.inter_subset_right, ?_⟩,
      b, hb, ?_⟩
    · exact fun h => hns ((h.symm.subset.trans Finset.inter_subset_left).trans
        (Finset.erase_subset _ _))
    · ext x
      have ha' := fun h : x ∈ a => ha h
      split_ifs at hab with hws <;> have := congrArg (x ∈ ·) hab <;>
        simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_erase, Finset.mem_insert,
          Finset.mem_singleton, eq_iff_iff] at * <;>
        grind
  · rintro ⟨a, ha, b, hb, hab⟩
    have hub := notMem_of_notMem_verts hu hb
    have hvb := notMem_of_notMem_verts hv hb
    have hwb := notMem_of_notMem_verts hw hb
    refine ⟨fun h => (mem_boundary.1 ha).2 fun x hx => ?_, ?_⟩
    · have h' := congrArg (x ∈ ·) hab
      have := h hx
      simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton,
        eq_iff_iff] at *
      grind
    · split_ifs with hws
      · refine ⟨{u, v}, mem_full.2 (Finset.Subset.refl _), b, hb, ?_⟩
        ext x
        have := congrArg (x ∈ ·) hab
        have : x ∈ a → x = u ∨ x = v := fun h => by simpa using (mem_boundary.1 ha).1 h
        simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton,
          eq_iff_iff] at *
        grind
      · rw [Finset.erase_eq_of_notMem hws] at hab
        exact ⟨a, (mem_boundary.1 ha).1, b, hb, hab⟩

theorem IsComplex.starEdge (hA : IsComplex A) : IsComplex (Stellar.starEdge u v w A) where
  finite := (hA.finite.union (hA.finite.image (insert w))).subset fun s ⟨_, hs⟩ => by
    by_cases hws : w ∈ s
    · rw [ite_eq_left hws] at hs
      exact Or.inr ⟨s.erase w, hA.mono hs Finset.subset_union_left, Finset.insert_erase hws⟩
    · exact Or.inl (by rwa [ite_eq_right hws] at hs)
  empty_mem :=
      ⟨fun h => by simpa using h (Finset.mem_insert_self u {v}), by simpa using hA.empty_mem⟩
  mono {s t} hs hts := by
    refine ⟨fun h => hs.1 (h.trans hts), ?_⟩
    by_cases hwt : w ∈ t
    · rw [ite_eq_left hwt]
      have := hs.2
      rw [ite_eq_left (hts hwt)] at this
      exact hA.mono this (Finset.union_subset_union (Finset.erase_subset_erase _ hts) subset_rfl)
    · rw [ite_eq_right hwt]
      by_cases hws : w ∈ s
      · have := hs.2
        rw [ite_eq_left hws] at this
        exact hA.mono this ((Finset.subset_erase.2 ⟨hts, hwt⟩).trans Finset.subset_union_left)
      · exact hA.mono (by simpa [ite_eq_right hws] using hs.2) hts

end Star

section Carried

variable {car : U → Finset V} {K : Set (Finset V)} {A B X L : Set (Finset U)}

omit [DecidableEq U] in
theorem Carried.union (hA : Carried car K A) (hB : Carried car K B) : Carried car K (A ∪ B) :=
  fun s hs => hs.elim (hA s) (hB s)

/-- A join is carried when all carriers of the first factor lie in one set which, with the carriers
of any member of the second factor, is contained in the base. -/
theorem carried_join {σ : Finset V} (hK : IsLowerSet K) (hX : ∀ x ∈ verts X, car x ⊆ σ)
    (hL : ∀ l ∈ L, σ ∪ l.biUnion car ∈ K) : Carried car K (join X L) := by
  rintro _ ⟨a, ha, l, hl, rfl⟩
  refine hK ?_ (hL l hl)
  intro x hx
  rw [Finset.mem_biUnion] at hx
  obtain ⟨y, hy, hxy⟩ := hx
  rw [Finset.mem_union]
  rcases Finset.mem_union.1 hy with hy | hy
  · exact Or.inl (hX y ⟨a, ha, hy⟩ hxy)
  · exact Or.inr (Finset.mem_biUnion.2 ⟨y, hy, hxy⟩)

end Carried

end CatLib.FusionCategory.Stellar

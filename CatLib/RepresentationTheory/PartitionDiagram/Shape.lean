/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:32:30 +08:00
-/
module

public import CatLib.RepresentationTheory.PartitionDiagram.SymbolLifting
public import CatLib.RepresentationTheory.SpechtCompleteness

/-! # Labeling the indecomposables of Deligne's category

Use the image of a projector in the group algebra on a minimal row.
A Young projector is primitive, and every nonzero element of the
group algebra can be compressed to one. The argument applies at
exceptional and generic parameters alike.
-/

@[expose] public section
noncomputable section
namespace CatLib.PartitionDiagram
open CategoryTheory Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {k : Type} [Field k] {t : k} {X : Row t} {V W : DeligneRep t}

/-- A nonzero symbol can be detected on one indecomposable summand
of any middle object. -/
theorem nonzero_component (a : (rows t).obj X ⟶ V) (b : V ⟶ (rows t).obj X)
    (ne : symbol X (a ≫ b) ≠ 0) :
    ∃ U, Indecomposable U ∧ ∃ s : Retract U V, symbol X ((a ≫ s.r) ≫ s.i ≫ b) ≠ 0 := by
  induction V using indecomposable_induction k (C := DeligneRep t) with
  | zero V z => exact (ne (by rw [z.eq_of_tgt a 0,zero_comp,map_zero])).elim
  | indec V i => exact ⟨V,i,.refl V,by simpa only [Retract.refl_i, Retract.refl_r,
      Category.id_comp, Category.comp_id] using ne⟩
  | sum V A B e j l =>
    let r : Retract A V := ⟨biprod.inl ≫ e.inv, e.hom ≫ biprod.fst, by simp⟩
    let s : Retract B V := ⟨biprod.inr ≫ e.inv, e.hom ≫ biprod.snd, by simp⟩
    have total : r.r ≫ r.i + s.r ≫ s.i = 𝟙 V := by
      change (e.hom ≫ biprod.fst) ≫ biprod.inl ≫ e.inv +
        (e.hom ≫ biprod.snd) ≫ biprod.inr ≫ e.inv = _
      rw [Category.assoc, Category.assoc, ← Preadditive.comp_add, ← Category.assoc,
        ← Category.assoc biprod.snd, ← Preadditive.add_comp, biprod.total]
      simp
    by_cases h : symbol X ((a ≫ r.r) ≫ r.i ≫ b) = 0
    · have hs : symbol X ((a ≫ s.r) ≫ s.i ≫ b) ≠ 0 := by
        intro z
        apply ne
        rw [← Category.id_comp b, ← total, Preadditive.add_comp, Preadditive.comp_add,
          map_add, Category.assoc r.r, Category.assoc s.r, ← Category.assoc a r.r,
          ← Category.assoc a s.r, h,z,add_zero]
      obtain ⟨U,i,q,w⟩ := l _ _ hs
      exact ⟨U,i,q.trans s,by simpa only [Retract.trans_i, Retract.trans_r, Category.assoc] using w⟩
    · obtain ⟨U,i,q,w⟩ := j _ _ h
      exact ⟨U,i,q.trans r,by simpa only [Retract.trans_i, Retract.trans_r, Category.assoc] using w⟩

variable [CharZero k] {n m : ℕ}

/-- A label specifies a projector on the minimal row, modulo diagrams
of smaller propagating rank. -/
def HasShape (V : DeligneRep t) {n : ℕ} (p : Nat.Partition n) : Prop :=
  ∃ r : Retract V ((rows t).obj (standard t n)),
    symbol (standard t n) (r.r ≫ r.i) = Specht.projector k p

theorem HasShape.of_iso {p : Nat.Partition n} (h : HasShape V p) (e : V ≅ W) : HasShape W p := by
  obtain ⟨r,s⟩ := h
  refine ⟨e.symm.retract.trans r,?_⟩
  change symbol _ ((r.r ≫ e.hom) ≫ e.inv ≫ r.i) = _
  rw [Category.assoc, e.hom_inv_id_assoc, s]

theorem hasShape_of_symbol (p : Nat.Partition n) (i : Indecomposable V)
    (a : (rows t).obj (standard t n) ⟶ V) (b : V ⟶ (rows t).obj (standard t n))
    (eq : symbol (standard t n) (a ≫ b) = Specht.projector k p) : HasShape V p := by
  have idem : IsIdempotentElem (symbol (standard t n) (a ≫ b)) := by
    rw [eq]
    exact Specht.projector_idem k p
  obtain ⟨r,hr⟩ := realize_symbol i a b idem (by rw [eq]; exact Specht.projector_ne_zero k p)
  exact ⟨r,hr.trans eq⟩

/-- Every partition labels an indecomposable, even at singular parameters. -/
theorem exists_of_shape (t : k) (p : Nat.Partition n) :
    ∃ V : DeligneRep t, Indecomposable V ∧ HasShape V p := by
  let R := standard t n
  let E := permMap R (Specht.projector k p)
  have id : E ≫ E = E := by rw [← permMap_mul, Specht.projector_idem]
  have he : symbol R E = Specht.projector k p := symbol_permMap _ _
  obtain ⟨V,i,s,h⟩ := nonzero_component E E
    (by rw [id, he]; exact Specht.projector_ne_zero k p)
  obtain ⟨c,hc⟩ := Specht.projector_corner k p (symbol R (s.r ≫ s.i))
  have eq : symbol R ((E ≫ s.r) ≫ s.i ≫ E) = c • Specht.projector k p := by
    rw [Category.assoc, ← Category.assoc s.r, symbol_comp, symbol_comp, he, hc]
  have ne : c ≠ 0 := fun z => h (eq.trans (by rw [z,zero_smul]))
  refine ⟨V,i,hasShape_of_symbol p i (c⁻¹ • (E ≫ s.r)) (s.i ≫ E) ?_⟩
  rw [Linear.smul_comp, map_smul, eq, inv_smul_smul₀ ne]

theorem shape_of_indecomposable [IsAlgClosed k] (i : Indecomposable V) :
    ∃ (n : ℕ) (p : Nat.Partition n), HasShape V p := by
  obtain ⟨n,⟨r⟩,m⟩ := minimal_row i
  let R := standard t n
  obtain ⟨p,b,c,e⟩ := Specht.compress k (n := n) (symbol_ne_zero i m r)
  refine ⟨n,p,hasShape_of_symbol p i
    (permMap R (c * Specht.projector k p) ≫ r.r)
    (r.i ≫ permMap R (Specht.projector k p * b)) ?_⟩
  rw [Category.assoc, ← Category.assoc r.r, symbol_comp, symbol_comp, symbol_permMap,
    symbol_permMap, ← mul_assoc]
  exact e

theorem iso_of_shape {p : Nat.Partition n} (i : Indecomposable V) (j : Indecomposable W)
    (h : HasShape V p) (l : HasShape W p) : Nonempty (V ≅ W) := by
  obtain ⟨r,hr⟩ := h
  obtain ⟨s,hs⟩ := l
  exact iso_of_equal_symbol i j r s (hr.trans hs.symm) (by rw [hr]; exact Specht.projector_ne_zero k p)

end CatLib.PartitionDiagram

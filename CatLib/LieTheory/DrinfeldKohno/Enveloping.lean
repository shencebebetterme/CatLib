/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, ChordDiagram/DrinfeldKohno, Lemmas/ChordDiagram/DrinfeldKohno, Lemmas/ChordDiagram/DrinfeldKohnoChords.
-/
module

public import CatLib.LieTheory.FreeGraded
public import CatLib.LieTheory.DrinfeldKohno.Horizontal
public import CatLib.LieTheory.DrinfeldKohno.Strands

@[expose] public section

namespace CatLib.LieTheory.DrinfeldKohno
open CatLib.ChordDiagram
variable (R : Type*) [CommRing R] {n : ℕ}

variable (n) in
/-- The part of degree `d` of the Drinfeld–Kohno Lie algebra, every generator having degree one:
the image of the part of degree `d` of the free Lie algebra on the chords. The relations being
homogeneous, the brackets of the parts of degree `d` and `e` lie in the part of degree `d + e`.

See more: lima-filho-schenck-holonomy-lie-algebras p.2
Convention: the part of degree zero is zero. -/
noncomputable def gradedPart (d : ℕ) : Submodule R (Algebra R (Fin n)) :=
  (FreeLieAlgebra.gradedPart R (Chord (Fin n)) d).map
    (mk R : FreeLieAlgebra R (Chord (Fin n)) →ₗ⁅R⁆ Algebra R (Fin n)).toLinearMap

end CatLib.LieTheory.DrinfeldKohno

namespace CatLib.LieTheory.DrinfeldKohno
variable (R : Type*) [CommRing R] {n : ℕ}

/-- The generators generate the Drinfeld–Kohno Lie algebra. -/
theorem lieSpan_residue :
    LieSubalgebra.lieSpan R (Algebra R (Fin n))
      {x | ∃ i j, i ≠ j ∧ x = residue R i j} = ⊤ := by
  refine eq_top_iff.mpr fun x _ => ?_
  induction x using Submodule.Quotient.induction_on with | _ a => ?_
  have h : a ∈ (⊤ : LieSubalgebra R (FreeLieAlgebra R (Chord (Fin n)))) := LieSubalgebra.mem_top a
  rw [← FreeLieAlgebra.eq_top_of_forall_of_mem
    (S := (LieSubalgebra.lieSpan R (Algebra R (Fin n))
      {x | ∃ i j, i ≠ j ∧ x = residue R i j}).comap (mk R)) fun c => ?_] at h
  · exact h
  · obtain ⟨z, hz⟩ := c
    induction z using Sym2.ind with
    | _ i j =>
      have hij : i ≠ j := fun e => hz (Sym2.mk_isDiag_iff.mpr e)
      exact LieSubalgebra.subset_lieSpan ⟨i, j, hij, (residue_of_ne R hij).symm⟩

variable {L : Type*} [LieRing L] [LieAlgebra R L]

/-- Two homomorphisms that agree on the generators are equal. -/
theorem lieHom_ext {φ ψ : Algebra R (Fin n) →ₗ⁅R⁆ L}
    (h : ∀ (i j : Fin n) (hij : i ≠ j), φ (gen R i j hij) = ψ (gen R i j hij)) : φ = ψ := by
  refine LieHom.ext fun a => ?_
  have ha : a ∈ LieSubalgebra.lieSpan R (Algebra R (Fin n))
      {x | ∃ i j, i ≠ j ∧ x = residue R i j} := by
    rw [lieSpan_residue]; exact LieSubalgebra.mem_top a
  induction ha using LieSubalgebra.lieSpan_induction with
  | mem a ha =>
    obtain ⟨i, j, hij, rfl⟩ := ha
    rw [residue_of_ne R hij, h i j hij]
  | zero => rw [map_zero, map_zero]
  | add a b _ _ ha hb => rw [map_add, map_add, ha, hb]
  | smul c a _ ha => rw [map_smul, map_smul, ha]
  | lie a b _ _ ha hb => rw [LieHom.map_lie, LieHom.map_lie, ha, hb]

end CatLib.LieTheory.DrinfeldKohno

/-
The Drinfeld–Kohno Lie algebra inside the horizontal chord diagrams.
-/

/-!
# The Drinfeld–Kohno Lie algebra inside the horizontal chord diagrams

The map `t_ij ↦ u_ij` from the Drinfeld–Kohno Lie algebra to the algebra of horizontal chord
diagrams respects the degrees, is injective in characteristic zero, and makes the algebra of
horizontal chord diagrams the universal enveloping algebra of the Drinfeld–Kohno Lie algebra.

## Main results

* `CatLib.LieTheory.DrinfeldKohno.toChords`, `toChords_injective`.
* `CatLib.LieTheory.DrinfeldKohno.mem_gradedPart_of_toChords_mem`.
* `CatLib.LieTheory.DrinfeldKohno.bijective_lift_toChords`.
-/

attribute [local instance 100] LieRing.ofAssociativeRing

namespace CatLib.LieTheory.DrinfeldKohno
open CatLib.ChordDiagram

variable (K : Type*) [CommRing K] (n : ℕ)

/-- The chord between two strands, `0` for a strand and itself. -/
noncomputable def chordFamily (i j : Fin n) : HorizontalAlgebra K n :=
  if h : i = j then 0 else HorizontalAlgebra.chord K i j h

/-- The chord family at two distinct strands. -/
theorem chordFamily_of_ne {i j : Fin n} (h : i ≠ j) :
    chordFamily K n i j = HorizontalAlgebra.chord K i j h :=
  dite_eq_right h

/-- The chords satisfy the infinitesimal pure braid relations for the commutator. -/
theorem exists_lieHom_chordFamily :
    ∃ φ : Algebra K (Fin n) →ₗ⁅K⁆ HorizontalAlgebra K n,
      ∀ (i j : Fin n) (h : i ≠ j), φ (gen K i j h) = chordFamily K n i j :=
  ExistsUnique.exists <| existsUnique_lieHom K _
    (fun i j h => by
      rw [chordFamily_of_ne K n h, chordFamily_of_ne K n h.symm]
      exact HorizontalAlgebra.chord_comm K i j h)
    (fun i j l m hij hlm hil him hjl hjm => by
      rw [chordFamily_of_ne K n hij, chordFamily_of_ne K n hlm,
        LieRing.of_associative_ring_bracket, sub_eq_zero]
      exact HorizontalAlgebra.chord_mul_chord_of_disjoint i j l m hij hlm hil him hjl hjm)
    (fun i j l hij hil hjl => by
      rw [chordFamily_of_ne K n hij, chordFamily_of_ne K n hil, chordFamily_of_ne K n hjl,
        LieRing.of_associative_ring_bracket, sub_eq_zero]
      exact HorizontalAlgebra.chord_mul_add i j l hij hil hjl)

/-- The map `t_ij ↦ u_ij` to the horizontal chord diagrams. -/
noncomputable def toChords : Algebra K (Fin n) →ₗ⁅K⁆ HorizontalAlgebra K n :=
  (exists_lieHom_chordFamily K n).choose

variable {n}

/-- The map to chord diagrams takes a generator to its chord. -/
theorem toChords_gen (i j : Fin n) (h : i ≠ j) :
    toChords K n (gen K i j h) = HorizontalAlgebra.chord K i j h :=
  ((exists_lieHom_chordFamily K n).choose_spec i j h).trans (chordFamily_of_ne K n h)

/-- The horizontal chord diagrams are the universal enveloping algebra of the Drinfeld–Kohno Lie
algebra. -/
theorem bijective_lift_toChords :
    Function.Bijective (UniversalEnvelopingAlgebra.lift K (toChords K n)) :=
  HorizontalAlgebra.bijective_lift_of_infinitesimalBraid (residue K) (residue_comm K)
    (lie_residue_of_disjoint K) (lie_residue_add K) (lieSpan_residue K) _
    fun i j h => by rw [residue_of_ne K h, toChords_gen]

/-- The map to chord diagrams respects the degrees. -/
theorem toChords_mem_gradedPart {d : ℕ} {a : Algebra K (Fin n)}
    (ha : a ∈ gradedPart K n d) : toChords K n a ∈ HorizontalAlgebra.gradedPart K n d := by
  obtain ⟨x, hx, rfl⟩ := ha
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨m, rfl, rfl⟩ := hx
    change toChords K n (mk K (FreeLieAlgebra.monomial K (Chord (Fin n)) m)) ∈ _
    induction m using FreeMagma.recOnMul with
    | ih1 c =>
      obtain ⟨i, j, h, rfl⟩ := CatLib.ChordDiagram.Chord.exists_eq_mk c
      change toChords K n (gen K i j h) ∈ HorizontalAlgebra.gradedPart K n 1
      rw [toChords_gen]
      exact HorizontalAlgebra.chord_mem_gradedPart_one i j h
    | ih2 a b iha ihb =>
      rw [FreeLieAlgebra.monomial_mul, LieHom.map_lie, LieHom.map_lie,
        LieRing.of_associative_ring_bracket]
      refine sub_mem (SetLike.mul_mem_graded iha ihb) ?_
      change _ ∈ HorizontalAlgebra.gradedPart K n (a.length + b.length)
      rw [add_comm]
      exact SetLike.mul_mem_graded ihb iha
  | zero => rw [map_zero, map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add, map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul, map_smul]; exact Submodule.smul_mem _ c hx

/-- The homogeneous parts span the Drinfeld–Kohno Lie algebra. -/
theorem iSup_gradedPart : ⨆ d, gradedPart K n d = ⊤ := by
  have h : Function.Surjective (mk K : FreeLieAlgebra K (Chord (Fin n)) →ₗ⁅K⁆ _).toLinearMap :=
    fun a => by
      induction a using Submodule.Quotient.induction_on with | _ x => exact ⟨x, rfl⟩
  simp only [gradedPart]
  rw [← Submodule.map_iSup, FreeLieAlgebra.iSup_gradedPart, Submodule.map_top,
    LinearMap.range_eq_top.mpr h]

section CharZero

variable (F : Type*) [Field F] [CharZero F]

/-- In characteristic zero the Drinfeld–Kohno Lie algebra embeds into the horizontal chord
diagrams. -/
theorem toChords_injective : Function.Injective (toChords F n) :=
  HorizontalAlgebra.injective_of_infinitesimalBraid (residue F) (residue_comm F)
    (lie_residue_of_disjoint F) (lie_residue_add F) (lieSpan_residue F) _
    fun i j h => by rw [residue_of_ne F h, toChords_gen]

/-- An element whose chord diagram is homogeneous of degree `d` has degree `d`. -/
theorem mem_gradedPart_of_toChords_mem {d : ℕ} {a : Algebra F (Fin n)}
    (h : toChords F n a ∈ HorizontalAlgebra.gradedPart F n d) : a ∈ gradedPart F n d := by
  obtain ⟨s, hs, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ a).mp
    ((iSup_gradedPart F).symm ▸ Submodule.mem_top : a ∈ ⨆ e, gradedPart F n e)
  suffices e : (s.sum fun _ x => x) = s d by rw [e]; exact hs d
  apply toChords_injective F
  rw [← DirectSum.decompose_of_mem_same (HorizontalAlgebra.gradedPart F n) h, Finsupp.sum,
    map_sum, DirectSum.decompose_sum, DFinsupp.finsetSum_apply, AddSubmonoidClass.coe_finsetSum]
  rw [Finset.sum_eq_single d]
  · exact DirectSum.decompose_of_mem_same _ (toChords_mem_gradedPart F (hs d))
  · intro e _ he
    exact DirectSum.decompose_of_mem_ne _ (toChords_mem_gradedPart F (hs e)) he
  · intro hd
    rw [Finsupp.notMem_support_iff.mp hd, map_zero, DirectSum.decompose_zero]
    rfl

end CharZero

end CatLib.LieTheory.DrinfeldKohno

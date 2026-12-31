/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 08:46:12 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SimultaneousResidues

/-! # Branch parameters in a varying polynomial family

All roots have germs in the closed field of parameters. The polynomial
need not be monic, squarefree, or of constant degree.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Evaluation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open Polynomial Filter
variable {T R K : Type} [CommRing R] [Field K] {u : Ultrafilter T}
local notation "Ω" => Germ (u : Filter T) K
local notation "π₀" => Germ.coeRingHom (R := K) (u : Filter T)

def constGerm (u : Ultrafilter T) : K →+* Germ (u : Filter T) K :=
  (Germ.coeRingHom (u : Filter T)).comp (Pi.constRingHom T K)

def coefficients (A : Subfield (Germ (u : Filter T) K)) : Subring (T → K) :=
  A.toSubring.comap (Germ.coeRingHom (u : Filter T))

def specialize (A : Subfield (Germ (u : Filter T) K)) (t : T) : coefficients A →+* K :=
  (Pi.evalRingHom (fun _ => K) t).comp (coefficients A).subtype

def generic (A : Subfield (Germ (u : Filter T) K)) : coefficients A →+* A :=
  ((Germ.coeRingHom (u : Filter T)).comp (coefficients A).subtype).codRestrict A
    (fun x => x.property)

theorem eval_family (f : R[X]) (v : T → R →+* K) (x : T → K) :
    π₀ (fun t => (f.map (v t)).eval (x t)) =
    (f.map ((π₀).comp (RingHom.pi v))).eval (π₀ x) := by
  induction f using Polynomial.induction_on' with
  | add f g a b =>
    simp only [Polynomial.map_add,eval_add]
    rw [a.symm,b.symm]
    exact map_add π₀ (fun t => (f.map (v t)).eval (x t)) (fun t => (g.map (v t)).eval (x t))
  | monomial i c =>
    simp only [map_monomial,eval_monomial, RingHom.comp_apply,← map_pow,← map_mul]
    rfl

variable (A : Subfield (Germ (u : Filter T) K)) (f : Polynomial (coefficients A))

theorem evaluates (x : T → K) :
    π₀ (fun t => (f.map (specialize A t)).eval (x t)) =
      ((f.map (generic A)).map A.subtype).eval (π₀ x) := by
  rw [eval_family,Polynomial.map_map]
  rfl

theorem root_mem (cl : IsAlgClosed A) (nz : f.map (generic A) ≠ 0) {x : T → K}
    (h : ∀ᶠ t in (u : Filter T), (f.map (specialize A t)).eval (x t) = 0) :
    π₀ x ∈ A := by
  obtain ⟨z,e⟩ := (IsAlgClosed.splits _).mem_range_of_isRoot nz (i := A.subtype)
    (x := π₀ x) (by rw [IsRoot,← evaluates]; exact Germ.coe_eq.mpr h)
  exact e ▸ z.property

theorem regular_value {c : K}
    (h : ((f.map (generic A)).map A.subtype).eval (constGerm u c) ≠ 0) :
    ∀ᶠ t in (u : Filter T), (f.map (specialize A t)).eval c ≠ 0 := by
  apply (u.em _).resolve_left
  intro e
  have z := evaluates A f (fun _ => c)
  exact h (z.symm.trans (Germ.coe_eq.mpr e))

theorem nonvanishing {c : K}
    (h : ∀ᶠ t in (u : Filter T), (f.map (specialize A t)).eval c ≠ 0) :
    ((f.map (generic A)).map A.subtype).eval (constGerm u c) ≠ 0 := by
  intro bad
  have eq : π₀ (fun t => (f.map (specialize A t)).eval c) = 0 :=
    (evaluates A f (fun _ => c)).trans bad
  obtain ⟨_,m,e⟩ := (h.and (Germ.coe_eq.mp eq)).exists
  exact m e

variable [Infinite K]

omit [Infinite K] in
theorem list_roots {g : K[X]} {d : ℕ} (nz : g ≠ 0) (l : g.natDegree ≤ d) (c : K) :
    ∃ b : Fin d → K, (∀ z, g.eval z = 0 → ∃ i, z = b i) ∧
      ∀ i, g.eval (b i) = 0 ∨ b i = c := by
  let S := g.roots.toFinset
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le (α := S) (β := Fin d) (by
    rw [Fintype.card_fin, Fintype.card_coe]
    exact (Multiset.toFinset_card_le _).trans ((card_roots' g).trans l))
  let e := fun _ : Fin d => c
  refine ⟨Function.extend j Subtype.val e,fun z h => ?_,fun i => ?_⟩
  · let a : S := ⟨z,Multiset.mem_toFinset.mpr ((mem_roots nz).mpr h)⟩
    exact ⟨j a,(j.injective.extend_apply Subtype.val e a).symm⟩
  by_cases h : ∃ a, j a = i
  · obtain ⟨a,rfl⟩ := h
    rw [j.injective.extend_apply]
    exact .inl ((mem_roots nz).mp (Multiset.mem_toFinset.mp a.property))
  exact .inr (Function.extend_apply' _ _ _ h)

theorem choose_samples (l : ℕ)
    (z : ∀ᶠ t in (u : Filter T), (f.map (specialize A t)).eval 0 ≠ 0)
    (o : ∀ᶠ t in (u : Filter T), (f.map (specialize A t)).eval 1 ≠ 0) :
    ∃ s : Finset K, 0 ∈ s ∧ 1 ∈ s ∧ l < s.card ∧
      ∀ᶠ t in (u : Filter T), ∀ i : s, (f.map (specialize A t)).eval i.val ≠ 0 := by
  let P := (f.map (generic A)).map A.subtype
  have hp : P ≠ 0 := fun e => nonvanishing A f z (by change P.eval _ = _; rw [e,eval_zero])
  let bad := (constGerm u) ⁻¹' {x | P.IsRoot x}
  have fin : bad.Finite :=
    (finite_setOfPred_isRoot hp).preimage (constGerm (K := K) u).injective.injOn
  let a := Set.Infinite.natEmbedding _ (Set.infinite_univ.sdiff fin)
  let v : ℕ → K := fun n => (a n).val
  let r := (Finset.range (l+1)).image v
  let s := insert 0 (insert 1 r)
  have inj : Injective v := fun _ _ e => a.injective (Subtype.ext e)
  have le : r.card ≤ s.card :=
    Finset.card_le_card (Finset.Subset.trans (Finset.subset_insert _ _) (Finset.subset_insert _ _))
  unfold r at le
  rw [Finset.card_image_of_injective _ inj,Finset.card_range] at le
  refine ⟨s,by simp [s],by simp [s],le,eventually_all.mpr fun i => ?_⟩
  have h := i.property
  simp only [s,Finset.mem_insert,r,Finset.mem_image] at h
  rcases h with h|h|⟨n,_,h⟩
  · rw [h]; exact z
  · rw [h]; exact o
  rw [← h]
  exact regular_value A f (a n).property.2

end CatLib.Frobenius.External.Companion.Evaluation

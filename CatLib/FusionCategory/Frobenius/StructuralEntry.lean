/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 05:13:16 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.RealizeLimit

/-! # Expressions in the normalized simple structural coefficients

The coefficients are functions of vertex bases. Equality only needs
to be checked on normalized bases. Each expression uses finitely many
constants in addition to the structural coefficients.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.BraidCoordinates
open CategoryTheory MonoidalCategory Filter FusionMultiplicity FusionMultiplicity.Rules
open Reynolds UltraLimit FusionTree
open scoped Classical NNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {I M J : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    {N : Rules I M} {k : Type} [Field k] (P : N.RigidForm k)
    (B : J → BraidedCategory P.Space)

inductive Structural : (Bases N k → k) → Prop where
  | const (x : k) : Structural (fun _ => x)
  | cup (a : I) : Structural (fun b => Vacuum.entry P a (gauge b))
  | cap (a : I) : Structural (fun b => Vacuum.entry P a (gauge b)⁻¹)
  | crossing (j : J) (t : Index I M) :
      Structural (fun b => (data N).act (gauge b) (braid P.data (B j)) t)
  | forward (a c d l : I) (x y : Path I M) :
      Structural (fun b => (gauge b • P.data).F a c d l x y)
  | backward (a c d l : I) (x y : Path I M) :
      Structural (fun b => (gauge b • P.data).G a c d l x y)
  | add {f g} : Structural f → Structural g → Structural (fun b => f b + g b)
  | mul {f g} : Structural f → Structural g → Structural (fun b => f b * g b)
  | congr {f g} : Structural f → (∀ b, Normalized b → f b = g b) → Structural g

namespace Structural
variable {P B}

theorem sum {T : Type} {f : T → Bases N k → k}
    (s : Finset T) (h : ∀ i ∈ s, Structural P B (f i)) :
    Structural P B (fun b => ∑ i ∈ s, f i b) := by
  induction s using Finset.induction_on with
  | empty => simpa using (const (P := P) (B := B) 0)
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self ..)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem specialize {f : Bases N k → k} (h : Structural P B f) :
    ∃ Z : Set k, Z.Finite ∧ ∀ {U : Ultrafilter ℕ} {w : AbsoluteValue k ℝ≥0}
      (e : k ≃+* FieldLimit U w), (∀ x ∈ Z, e x = incl U w x) →
      ∀ (b : ℕ → Bases N k) (b' : Bases N k), (∀ n, Normalized (b n)) →
        Normalized b' → Realized P B e b b' →
          Specializes U w (fun n => f (b n)) (e (f b')) := by
  induction h with
  | const x =>
    refine ⟨{x},Set.finite_singleton _,fun {U w} e he _ _ _ _ _ => ?_⟩
    rw [he x rfl]
    exact Specializes.constant U w x
  | cup a => exact ⟨∅,Set.finite_empty,fun _ _ _ _ _ _ h => h.cup a⟩
  | cap a => exact ⟨∅,Set.finite_empty,fun _ _ _ _ _ _ h => h.cap a⟩
  | crossing j t => exact ⟨∅,Set.finite_empty,fun _ _ _ _ _ _ h => h.crossing j t⟩
  | forward a c d l x y =>
    exact ⟨∅,Set.finite_empty,fun _ _ _ _ _ _ h => h.forward a c d l x y⟩
  | backward a c d l x y =>
    exact ⟨∅,Set.finite_empty,fun _ _ _ _ _ _ h => h.backward a c d l x y⟩
  | add _ _ ih jh =>
    obtain ⟨Z,hZ,H⟩ := ih
    obtain ⟨Y,hY,K⟩ := jh
    refine ⟨Z ∪ Y, hZ.union hY, fun e he b t h h' r => ?_⟩
    rw [map_add]
    exact (H e (fun x hx => he x (.inl hx)) b t h h' r).add
      (K e (fun x hx => he x (.inr hx)) b t h h' r)
  | mul _ _ ih jh =>
    obtain ⟨Z,hZ,H⟩ := ih
    obtain ⟨Y,hY,K⟩ := jh
    refine ⟨Z ∪ Y, hZ.union hY, fun e he b t h h' r => ?_⟩
    rw [map_mul]
    exact (H e (fun x hx => he x (.inl hx)) b t h h' r).mul
      (K e (fun x hx => he x (.inr hx)) b t h h' r)
  | congr _ hg ih =>
    obtain ⟨Z,hZ,H⟩ := ih
    refine ⟨Z,hZ,fun e he b t h h' r => ?_⟩
    rw [← hg t h']
    exact (H e he b t h h' r).congr (Eventually.of_forall fun n => hg (b n) (h n))

end Structural
end CatLib.Frobenius.BraidCoordinates

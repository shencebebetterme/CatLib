/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 12:13:29 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DeckProjection
public import CatLib.FusionCategory.Frobenius.GeneratedFields

/-! # Finite Galois fields containing the detector functions and all arrangement roots -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Detectors

open CatLib.Frobenius.External.Companion.Affine Affine.NormalExtension
open ColoredCoordinates ColoredBraid Arrangement Arrangement.Diagonal MvPolynomial

variable {ι : Type*} {n : ℕ} {w : Fin n → ι} {l K : Type} [Field l] [Finite l] [Field K]
    [Algebra (AlgebraicClosure l) K] {P : NormalExtension (Base w l)} {A : Constants P l}

local notation "𝕜" => AlgebraicClosure l

namespace Frame

variable (M : Frame A K) (Y : RootFrame P)

open IntermediateField

variable (hn : (n:AlgebraicClosure l) ≠ 0) {Q : Type} [Group Q] {π : A.degree.ker →* Q}
    {T : Set P.S} {m : ℕ} {y : Form n → Kˣ}

def gens (T : Set P.S) (y : Form n → Kˣ) := M.j '' T ∪ range (values y)

theorem finite_gens (t : Detects π T) : (M.gens T y).Finite :=
  (t.fin.image M.j).union (finite_range _)

theorem permutes : Diagonal.Invariant (M.x Y) (colorPerm w) (M.field Y hn) := by
  intro g z hz
  rw [field,field_eq] at hz ⊢
  let F := adjoin 𝕜 (range (M.x Y))
  obtain ⟨s,e⟩ := g.property
  induction hz using adjoin_induction with
  | mem _ m =>
    obtain ⟨i,rfl⟩ := m
    rw [e]
    exact subset_adjoin _ _ (mem_range_self _)
  | algebraMap c => rw [g.val.commutes]; exact F.algebraMap_mem _
  | add _ _ _ _ a b => rw [map_add]; exact add_mem a b
  | mul _ _ _ _ a b => rw [map_mul]; exact mul_mem a b
  | inv _ _ a => rw [map_inv₀]; exact F.inv_mem a

theorem moves (t : Detects π T) (pos : 0 < m)
    (pow : ∀ d, y d ^ m = units (M.independent Y) hn d) (g : M.group Y) :
    ∀ z ∈ M.gens T y, g.val z ∈ adjoin (M.field Y hn) (M.gens T y) := by
  rintro _ (⟨s,hs,rfl⟩|⟨d,rfl⟩)
  · rw [← M.acts Y]
    exact subset_adjoin _ _ (.inl ⟨_,t.stable _ _ hs,rfl⟩)
  obtain ⟨s,e⟩ := g.property
  let a := Units.map g.val.toMonoidHom (y d)
  have root (b) : (y b).val ^ m = form (M.x Y) b := by
    rw [← Units.val_pow_eq_pow_val,pow]
    rfl
  have same : a.val ^ m = (y (Diagonal.rename s.val d)).val ^ m := by
    change g.val (y d).val ^ m = _
    rw [← map_pow,root,root,← rename_form]
    exact (form_map g.val.toRingHom (M.x Y) d).trans (congrArg (fun u => form u d) (funext e))
  obtain ⟨c,hc⟩ := root_ratio (k := 𝕜) pos a _ same
  change a.val ∈ _
  rw [hc]
  exact mul_mem ((adjoin (M.field Y hn) (M.gens T y)).algebraMap_mem
    ⟨_,(M.field Y hn).algebraMap_mem c⟩)
    (subset_adjoin _ _ (.inr (mem_range_self (f := values y) _)))

variable [IsAlgClosed K]

theorem galois (t : Detects π T) (pos : 0 < m) (ne : (m:K) ≠ 0)
    (pow : ∀ d, y d ^ m = units (M.independent Y) hn d) :
    FiniteDimensional (M.field Y hn) (adjoin (M.field Y hn) (M.gens T y)) ∧
      IsGalois (M.field Y hn) (adjoin (M.field Y hn) (M.gens T y)) := by
  have := M.algebraic Y hn
  apply generated_galois (M.finite_gens t)
  · rintro _ (⟨s,_,rfl⟩|⟨d,rfl⟩)
    · exact M.separable Y hn _
    apply root_separable ne (y d).ne_zero
    change (y d).val ^ m ∈ _
    rw [← Units.val_pow_eq_pow_val,pow]
    exact subset_adjoin _ _ (mem_range_self (f := values (units (M.independent Y) hn)) d)
  intro g
  exact M.moves Y hn t pos pow (ordered _ _ g (colorPerm w))

end Frame
end Detectors

end CatLib.Frobenius.External.Companion.Specialization

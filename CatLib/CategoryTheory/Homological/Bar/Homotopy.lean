/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 01:24:56 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Bar.Comparison
public import CatLib.CategoryTheory.Homological.Bar.Boundary

/-! # Uniqueness of relative lifts on cohomology

The same homotopy argument works when the bottom maps differ by
a boundary. The induction records consecutive components of the
homotopy and keeps the primitive in degree zero equal to zero.
-/

@[expose] public section
noncomputable section
namespace CatLib.Augmented
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C D : Type*} [Category* C] [Category* D] [Abelian C]
  {U : C ⥤ D} [U.PreservesEpimorphisms] [U.PreservesMonomorphisms]
  {P Q : Augmented C}

namespace Lifting
variable (hP : P.Resolves U) (hQ : Q.Resolves U) {m : ℕ}
  {g g' : P.obj (m+1) ⟶ Q.obj 0} (l : P.Lifting Q m g) (l' : P.Lifting Q m g')
include hP hQ

omit [U.PreservesMonomorphisms] in
theorem lift_primitive (hg : P.Boundary m (g - g')) :
    ∃ s : P.obj m ⟶ Q.obj 1, (m = 0 → s = 0) ∧ P.d m ≫ s ≫ Q.d 0 = g - g' := by
  obtain ⟨b, hb, e⟩ := hg
  cases m with
  | zero =>
    exact ⟨0, fun _ => rfl, by rw [← e, hb rfl, zero_comp]⟩
  | succ m =>
    obtain ⟨s, hs⟩ := hQ.first (hP.projective m) b
    exact ⟨s, by simp, by rw [hs, e]⟩

theorem homotopyAt (hg : P.Boundary m (g - g')) (n : ℕ) :
    ∃ (b : P.obj (m+n) ⟶ Q.obj (n+1)) (c : P.obj (m+n+1) ⟶ Q.obj (n+2)),
      (m+n = 0 → b = 0) ∧
      l.map n - l'.map n = P.d (m+n) ≫ b + c ≫ Q.d (n+1) := by
  induction n with
  | zero =>
    obtain ⟨s, hs, e⟩ := lift_primitive hP hQ hg
    have z : (l.map 0 - l'.map 0 - P.d m ≫ s) ≫ Q.d 0 = 0 := by
      rw [Preadditive.sub_comp, Preadditive.sub_comp, l.start, l'.start, assoc, e, sub_self]
    obtain ⟨a, ha⟩ := hQ.next (hP.projective m) 0 _ z
    exact ⟨s, a, hs, by erw [ha, add_sub_cancel]⟩
  | succ n ih =>
    obtain ⟨b, c, _, e⟩ := ih
    have z : (l.map (n+1) - l'.map (n+1) - P.d (m+n+1) ≫ c) ≫ Q.d (n+1) = 0 := by
      rw [Preadditive.sub_comp, Preadditive.sub_comp, ← l.step, ← l'.step,
        ← Preadditive.comp_sub, e, Preadditive.comp_add, ← assoc, P.square, zero_comp,
        zero_add, assoc, sub_self]
    obtain ⟨a, ha⟩ := hQ.next (hP.projective (m+n+1)) (n+1) _ z
    exact ⟨c, a, by simp, by erw [ha, add_sub_cancel]⟩

/-- In particular the class of the Yoneda product is independent
of the choice of lift and of the first cocycle representative. -/
theorem compose_congr (hg : P.Boundary m (g - g')) (n : ℕ) {Y : C}
    {f : Q.obj (n+1) ⟶ Y} (hf : Q.d (n+1) ≫ f = 0) :
    P.Boundary (m+n) (l.compose n f - l'.compose n f) := by
  obtain ⟨b, c, hb, e⟩ := homotopyAt hP hQ l l' hg n
  exact ⟨b ≫ f, fun h => by rw [hb h, zero_comp], by
    rw [compose, compose, ← Preadditive.sub_comp, e, Preadditive.add_comp, assoc, assoc,
      hf, comp_zero, add_zero]⟩

end Lifting

end CatLib.Augmented

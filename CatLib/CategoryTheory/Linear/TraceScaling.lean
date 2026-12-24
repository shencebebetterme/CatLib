/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 15:12:17 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.KaroubianRadical

/-! # From dimension scaling to trace scaling

Etingof–Ostrik, Lemma 3.21. A cyclic trace vanishing on nilpotents is
determined by its values on indecomposable identities. Pulling back along
a linear functor then turns an assertion about dimensions into a formula
for all endomorphisms.
-/

@[expose] public section
noncomputable section
namespace CatLib.CyclicTrace
open CategoryTheory Limits
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts
variable {k C D V : Type*} [Field k] [Category* C] [Category* D] [AddCommGroup V] [Module k V]

section Preadditive
variable [Preadditive C] [Linear k C] [Preadditive D] [Linear k D]

/-- Pull a cyclic trace back along a linear functor. -/
def comap (t : CyclicTrace k D V) (F : C ⥤ D) [F.Additive] [F.Linear k] : CyclicTrace k C V where
  tr X := (t.tr (F.obj X)).comp (F.mapLinearMap k)
  cyclic f g := by
    change t.tr _ (F.map (f ≫ g)) = t.tr _ (F.map (g ≫ f))
    rw [F.map_comp, F.map_comp]
    exact t.cyclic _ _

theorem killsNilpotents_comap (t : CyclicTrace k D V) (ht : t.KillsNilpotents)
    (F : C ⥤ D) [F.Additive] [F.Linear k] : (t.comap F).KillsNilpotents := by
  rintro X f ⟨n,h⟩
  apply ht (F.mapEnd X f)
  exact ⟨n, by rw [← map_pow, h]; exact End.ext (F.map_zero _ _)⟩

variable [IsAlgClosed k] [HasBinaryBiproducts C] [IsIdempotentComplete C]
    [∀ X : C, FiniteDimensional k (X ⟶ X)]

/-- A cyclic trace whose dimensions vanish on indecomposables is zero
if it kills nilpotents. -/
theorem zero_of_indecomposable_dimensions (t : CyclicTrace k C V) (ht : t.KillsNilpotents)
    (h : ∀ X : C, Indecomposable X → t.tr X (𝟙 X) = 0) (X : C) (f : X ⟶ X) :
    t.tr X f = 0 := by
  obtain ⟨I,_,A,d,u,p,e⟩ := indecomposable_resolution k X
  rw [← Category.id_comp f, ← e, Preadditive.sum_comp, map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [Category.assoc, t.cyclic (p i)]
  obtain ⟨a,ha⟩ := t.trace_scalar_karoubian ht (d i) ((u i ≫ f) ≫ p i)
  rw [ha, h _ (d i), smul_zero]

/-- Scaling the dimensions on indecomposable objects suffices. The
linear functor need not take indecomposables to indecomposables. -/
theorem trace_scaling (s : CyclicTrace k C V) (hs : s.KillsNilpotents)
    (t : CyclicTrace k D V) (ht : t.KillsNilpotents) (F : C ⥤ D) [F.Additive] [F.Linear k] (a : k)
    (h : ∀ X : C, Indecomposable X → t.tr (F.obj X) (𝟙 _) = a • s.tr X (𝟙 X))
    (X : C) (f : X ⟶ X) : t.tr (F.obj X) (F.map f) = a • s.tr X f := by
  let b := t.comap F
  let w : CyclicTrace k C V := {
    tr Y := b.tr Y - a • s.tr Y
    cyclic := by
      intros
      simp only [LinearMap.sub_apply, LinearMap.smul_apply]
      rw [b.cyclic, s.cyclic] }
  have hw : w.KillsNilpotents := by
    intro Y g hg
    change b.tr Y g.asHom - a • s.tr Y g.asHom = 0
    rw [show b.tr Y g.asHom = 0 from t.killsNilpotents_comap ht F g hg, hs g hg,
      smul_zero, sub_zero]
  apply sub_eq_zero.mp
  refine w.zero_of_indecomposable_dimensions hw ?_ X f
  intro Y d
  change t.tr (F.obj Y) (F.map (𝟙 Y)) - a • s.tr Y (𝟙 Y) = 0
  rw [F.map_id, h Y d, sub_self]

end Preadditive

section Abelian
variable [Abelian C] [Linear k C] [Abelian D] [Linear k D]

/-- In abelian categories the nilpotent condition is automatic by cyclicity. -/
theorem killsNilpotents_of_abelian (s : CyclicTrace k C V) : s.KillsNilpotents :=
  fun _ f hf => s.trace_nilpotent f hf

variable [IsAlgClosed k] [LocallyFinite k C]

/-- Etingof–Ostrik 3.21 in the abelian case, for arbitrary linear functors. -/
theorem trace_scaling_abelian (s : CyclicTrace k C V) (t : CyclicTrace k D V)
    (F : C ⥤ D) [F.Additive] [F.Linear k] (a : k)
    (h : ∀ X : C, t.tr (F.obj X) (𝟙 _) = a • s.tr X (𝟙 X))
    (X : C) (f : X ⟶ X) : t.tr (F.obj X) (F.map f) = a • s.tr X f := by
  let (Y : C) : FiniteDimensional k (Y ⟶ Y) := LocallyFinite.hom_finite Y Y
  exact s.trace_scaling s.killsNilpotents_of_abelian t t.killsNilpotents_of_abelian F a
    (fun Y _ => h Y) X f

end Abelian
end CatLib.CyclicTrace

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:24:20 +08:00
-/
module

public import CatLib.FusionCategory.Finiteness.MultifusionForm
public import CatLib.TensorCategory.Braided.Fusion
public import CatLib.NumberTheory.ComplexFieldEmbedding
public import Mathlib.Algebra.AlgebraicCard

/-! # Simultaneous descent of the braiding and tensor product

Work over the relative algebraic closure of a finitely generated field.
This lets us embed all coefficients into ℂ without assuming an embedding
of the original ground field.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Semisimple AlgebraicFrame Filter Cardinal
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]

/-- A countable algebraically closed subfield containing the given coefficients. -/
def fieldOfEntries (S : Finset k) : IntermediateField ℚ k :=
  (algebraicClosure (IntermediateField.adjoin ℚ (S : Set k)) k).restrictScalars ℚ

instance (S : Finset k) : IsAlgClosed (fieldOfEntries S) :=
  show IsAlgClosed (algebraicClosure (IntermediateField.adjoin ℚ (S : Set k)) k) from
    IsAlgClosure.isAlgClosed (IntermediateField.adjoin ℚ (S : Set k))

instance (S : Finset k) : Countable (fieldOfEntries S) := by
  let E := IntermediateField.adjoin ℚ (S : Set k)
  have small : Countable E := by
    apply Cardinal.mk_le_aleph0_iff.mp
    have h := IntermediateField.lift_cardinalMk_adjoin_le ℚ (S : Set k)
    exact (Cardinal.lift_uzero _ ▸ h).trans (sup_le (sup_le
      (by simpa only [lift_le_aleph0] using (Cardinal.mk_le_aleph0 (α := ℚ)))
      (by simp)) le_rfl)
  change Set.Countable (algebraicClosure E k : Set k)
  exact (Algebraic.countable E k).mono fun _ h => mem_algebraicClosure_iff.mp h

omit [IsAlgClosed k] in
theorem eventually_mem_fieldOfEntries (a : k) :
    ∀ᶠ S : Finset k in atTop, a ∈ fieldOfEntries S := by
  filter_upwards [eventually_ge_atTop ({a} : Finset k)] with S h
  let E := IntermediateField.adjoin ℚ (S : Set k)
  have ha : a ∈ E := IntermediateField.subset_adjoin _ _ (h (Finset.mem_singleton_self _))
  exact (algebraicClosure E k).algebraMap_mem ⟨a,ha⟩

namespace Semisimple.AlgebraicFrame
variable {C : Type*} [Category* C] [MultifusionCategory k C] {X Y : C}
    (A : AlgebraicFrame k X) (B : AlgebraicFrame k Y)

/-- All entries of a matrix lie in one countable field. -/
theorem eventually_entries (f : X ⟶ Y) :
    ∀ᶠ S : Finset k in atTop, A.DefinedOver B (fieldOfEntries S) f := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  let g := A.ι i ≫ f ≫ B.π j
  by_cases hz : g = 0
  · exact Eventually.of_forall fun _ => Or.inl hz
  let := isIso_of_hom_simple hz
  have eq : A.label i = B.label j := by simpa using SimpleClass.of_eq_iff.mpr ⟨asIso g⟩
  have factor {l m : SimpleClass C} (e : l = m) (u : l.rep ⟶ m.rep) :
      ∃ a : k, u = a • eqToHom (congrArg SimpleClass.rep e) := by
    subst m
    obtain ⟨a,ha⟩ := (split_of_isAlgClosed C k l.rep).2 (End.of u)
    exact ⟨a,congrArg End.asHom ha.symm⟩
  obtain ⟨a,ha⟩ := factor eq g
  exact (eventually_mem_fieldOfEntries a).mono fun _ h => Or.inr ⟨eq,a,h,ha⟩

theorem eventually_iso_entries (e : X ≅ Y) :
    ∀ᶠ S : Finset k in atTop, A.IsoOver B (fieldOfEntries S) e :=
  (A.eventually_entries B e.hom).and (B.eventually_entries A e.inv)

end Semisimple.AlgebraicFrame

namespace AlgebraicTensorCoordinates
variable {C : Type*} [Category* C] [BraidedFusionCategory k C] (P : AlgebraicTensorCoordinates k C)

/-- All tensor and braiding data over the same field. -/
structure BraidedOver (K : IntermediateField ℚ k) : Prop extends P.DefinedOver K where
  braid (i j : SimpleClass C) :
    ((simple k i).tensor P.binary (simple k j)).IsoOver
      ((simple k j).tensor P.binary (simple k i)) K (β_ i.rep j.rep)

/-- The braiding only adds finitely many matrices to the data. -/
theorem eventually_braidedOver :
    ∀ᶠ S : Finset k in atTop, P.BraidedOver (fieldOfEntries S) := by
  have := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  let b (i j : SimpleClass C) := (simple k i).tensor P.binary (simple k j)
  have m (i j : SimpleClass C) := (P.binary i j).eventually_entries (P.binary i j) (𝟙 _)
  have a (i j l : SimpleClass C) :=
    ((b i j).tensor P.binary (simple k l)).eventually_iso_entries
      ((simple k i).tensor P.binary (b j l)) (α_ i.rep j.rep l.rep)
  have u (i : SimpleClass C) := (P.unit.tensor P.binary (simple k i)).eventually_iso_entries
    (simple k i) (λ_ i.rep)
  have v (i : SimpleClass C) := ((simple k i).tensor P.binary P.unit).eventually_iso_entries
    (simple k i) (ρ_ i.rep)
  have c (i j : SimpleClass C) := (b i j).eventually_iso_entries (b j i) (β_ i.rep j.rep)
  filter_upwards [P.unit.eventually_entries P.unit (𝟙 _),
    eventually_all.mpr fun i => eventually_all.mpr (m i),
    eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr (a i j),
    eventually_all.mpr u, eventually_all.mpr v, eventually_all.mpr fun i => eventually_all.mpr (c i)]
    with S h m a u v c
  exact ⟨⟨h,m,a,u,v⟩,c⟩

end AlgebraicTensorCoordinates
end CatLib

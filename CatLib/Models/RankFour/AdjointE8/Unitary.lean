/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:10:01 +08:00
-/
module

public import CatLib.TensorCategory.BraidedAutoequivalence
public import CatLib.FusionCategory.Unitarity.Condensation
public import CatLib.Models.RankFour.AdjointE8
public import CatLib.Models.SlTwo.UnitarySubcategory

/-! # The unitary realization of the adjoint E₈ category

The algebra at level 28 has four distinct constituents. Normalize it on
the Hilbert space model, then restrict the equivalence on modules to the
four even vertices, retaining the numbering of the original graph.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.AdjointE8
open CategoryTheory FusionTable SlTwo SlTwo.SU2 SlTwo.SU2.E8
attribute [local instance] comm moduleFusion moduleRigid modulePreadditive Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1400000

theorem commutative_endomorphisms : QuantumSchur.Commuting algebra.X := by
  apply QuantumSchur.commuting_of_finrank_le_one
  intro i
  obtain ⟨a,rfl⟩ := (SU2.labels 28).surjective i
  let j : (SU2.labels 28 a).rep ≅ line 28 a := SimpleClass.repOfIso (line 28 a)
  rw [(Linear.homCongr ℂ j (Iso.refl algebra.X)).finrank_eq,mult]
  split <;> decide

/-- All eight simple modules are realized in a unitary fusion category. -/
theorem unitary_modules :
    ∃ (E : Type 1) (_ : CategoryTheory.Category.{0} E) (_ : UFC E),
      TensorCategory.IsTensorEquivalent ℂ E Modules := by
  let := CatLib.inverseBraided (forgetBases 28)
  let := Equivalence.inverseLinear (R := ℂ) (forgetBases 28)
  let : (forgetBases 28).inverse.Additive := Functor.additive_of_preserves_binary_products _
  exact QuantumSchur.unitary_modules_of_equivalence (forgetBases 28).inverse
    (UnitaryBraidedFusionCategory.braiding_unitary) algebra.X etale commutative_endomorphisms

local instance : Fintype (SimpleClass Modules) := Fintype.ofEquiv _ numbering

theorem exists_unitary :
    ∃ (P : UnitaryRealization.{1,0} Model.adjointE8.table_laws) (e : P.C ≌ Category),
      e.functor.Linear ℂ ∧ Nonempty e.functor.Monoidal ∧
      ∀ i, SimpleClass.equivOfEquivalence e (P.labels i) = labels i := by
  obtain ⟨E,c,u,t⟩ := unitary_modules
  obtain ⟨e,m,a,l⟩ := (TensorCategory.isTensorEquivalent_iff ℂ _ _).mp t
  let := SimpleClass.fintype ℂ E
  let := (ClosedSimpleClasses.comapEquivalence ℂ e even).unitaryFusionCategory
  let g := ClosedSimpleClasses.restrictEquivalence ℂ e even
  refine ⟨.ofTableEquivalence _ labels table g,g,?_,⟨?_⟩,?_⟩
  · exact inferInstanceAs ((ClosedSimpleClasses.restrictEquivalence ℂ e even).functor.Linear ℂ)
  · exact inferInstanceAs (ClosedSimpleClasses.restrictEquivalence ℂ e even).functor.Monoidal
  · exact UnitaryRealization.ofTableEquivalence_labels _ labels table g

def unitaryRealization : UnitaryRealization.{1,0} Model.adjointE8.table_laws :=
  exists_unitary.choose

theorem unitary_labels :
    ∃ e : unitaryRealization.C ≌ Category,
      e.functor.Linear ℂ ∧ Nonempty e.functor.Monoidal ∧
      ∀ i, SimpleClass.equivOfEquivalence e (unitaryRealization.labels i) = labels i :=
  exists_unitary.choose_spec

end CatLib.RankFour.AdjointE8

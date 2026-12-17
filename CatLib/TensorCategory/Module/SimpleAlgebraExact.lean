/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:45:06 +08:00
-/
module

public import CatLib.TensorCategory.Module.StableRadical
public import CatLib.TensorCategory.Module.FiniteFunctorCategory
public import CatLib.TensorCategory.Module.RegularAlgebraModule

/-! # A simple algebra in a finite tensor category is exact

The step in the corrected proof of EGNO 8.12.3 uses
Coulembier–Stroiński–Zorman, *Simple algebras and exact module categories*,
Theorem 7.1. For the simple-to-exact implication it suffices to rule out the
stable radical on maps into projectives. A projective embeds in a translate
of the regular module. Transpose along the dual action, then freely extend
to a bimodule map. A nonzero such map would generate the regular bimodule,
contradicting the radical condition on maps to simple right modules.
-/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory MonoidalCategory MonoidalLeftAction Limits
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

namespace InStableRadical

variable {C M : Type*} [Category* C] [MonoidalCategory C] [Category* M] [Abelian M]
    [MonoidalLeftAction C M]

/-- A radical map onto a finite-length object forces that object to be zero. -/
theorem isZero_of_epi {T Q : M} {f : T ⟶ Q} (h : InStableRadical C f) [Epi f]
    (fin : HasFiniteLength Q) : IsZero Q := by
  by_contra nz
  obtain ⟨s,g,eg⟩ := fin.exists_epi_simple nz
  have eq := h (𝟙_ C) s.rep ((λₗ[C] Q).hom ≫ g)
  simp only [unit_actionHomRight, Category.assoc, Iso.inv_hom_id_assoc] at eq
  exact Simple.not_isZero _ (IsZero.of_epi_eq_zero _ eq)

/-- A simple left action object has no nonzero stable radical maps
into its underlying object. Freely adjoining the action makes any
nonzero such map an epimorphism, still in the stable radical. -/
theorem zero_to_simple_action {A : C} [MonObj A] [(actionLeft M A).Additive]
    [PreservesFiniteColimits (actionLeft M A)] (R : LeftActionModules M A) [Simple R]
    (fin : HasFiniteLength R.A) {T : M} {f : T ⟶ R.A} (h : InStableRadical C f) : f = 0 := by
  let L := leftActionMonad M A
  let g : L.free.obj T ⟶ R := L.free.map f ≫ ⟨R.a, R.assoc.symm⟩
  by_cases gz : g = 0
  · have eq : L.η.app T ≫ g.f = f := by
      change L.η.app T ≫ L.map f ≫ R.a = f
      rw [← Category.assoc, ← L.η.naturality, Category.assoc, R.unit]
      exact Category.comp_id f
    rw [← eq, gz]
    change L.η.app T ≫ (0 : L.obj T ⟶ R.A) = 0
    exact comp_zero
  have := epi_of_nonzero_to_simple gz
  have := L.forget.map_epi g
  have hz : IsZero R.A :=
    isZero_of_epi (C := C) (f := L.forget.map g) ((h.translate A).postcomp R.a) fin
  exact hz.eq_zero_of_tgt f

/-- By duality, vanishing on an object implies vanishing on all its translates. -/
theorem zero_of_mono_translate [RigidCategory C] {R Q T : M} (X : C) (j : Q ⟶ X ⊙ₗ R)
    [Mono j] (vanish : ∀ {Y : M} (g : Y ⟶ R), InStableRadical C g → g = 0)
    {f : T ⟶ Q} (h : InStableRadical C f) : f = 0 := by
  let adj := actionDualAdjunction M X (Xᘁ)
  obtain ⟨g,hg⟩ := (adj.homEquiv Q R).surjective j
  have z : (actionLeft M (Xᘁ : C)).map f ≫ g = 0 :=
    vanish _ ((h.translate (Xᘁ : C)).postcomp g)
  have := (actionLeft_exact (M := M) X).2
  apply (cancel_mono j).mp
  rw [zero_comp, ← hg, ← adj.homEquiv_naturality_left, z, Adjunction.homEquiv_unit,
    Functor.map_zero, comp_zero]

end InStableRadical

namespace Bimodule
variable (k : Type*) [Field k] {C : Type*} [Category* C] [FiniteTensorCategory k C]
    (A : Mon C) [Simple ((toActionModules A A).obj (Bimod.regular A))]

include k in
/-- The stable radical vanishes on maps into projective right modules over
a simple algebra. This uses no assumption on the characteristic. -/
theorem stableRadical_zero_of_simple {T Q : RightModules A.X} [Projective Q] (f : T ⟶ Q)
    (h : InStableRadical C f) : f = 0 := by
  let R := (toActionModules A A).obj (Bimod.regular A)
  have finM := RightModules.finiteAbelian_of_preservesFiniteColimits k A.X
  have fin : HasFiniteLength R.A := finM.toLocallyFinite.finite_length R.A
  let p : Q.A ⊙ₗ R.A ⟶ Q := RightModules.actionMap Q
  have : Epi p := by
    have : IsSplitEpi Q.a := IsSplitEpi.mk' ⟨_, Q.unit⟩
    exact @Monad.algebra_epi_of_epi _ _ (rightModuleMonad A.X) _ _ p (inferInstanceAs (Epi Q.a))
  let j := Projective.factorThru (𝟙 Q) p
  have : IsSplitMono j := IsSplitMono.mk' ⟨p, Projective.factorThru_comp ..⟩
  exact h.zero_of_mono_translate Q.A j (fun _ hg => hg.zero_to_simple_action R fin)

/-- The simple-algebra case of the exactness criterion, with simplicity
taken in the category of bimodules, as needed in the corrected EGNO 8.12.3. -/
theorem exact_of_simple [IsAlgClosed k] : IsExactModuleAction C (RightModules A.X) := by
  have := RightModules.finiteAbelian_of_preservesFiniteColimits k A.X
  exact exact_of_stable_radical_zero k (rightModuleMonad A.X).forget
    (fun _ _ => Iso.refl _) (fun f => stableRadical_zero_of_simple k A f)

end Bimodule
end CatLib

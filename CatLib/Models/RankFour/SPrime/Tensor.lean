/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:07:32 +08:00
-/
module

public import CatLib.Models.RankFour.SPrime.NormalForm
public import CatLib.FusionCategory.FSymbol.NormalForm

/-! # Tensor classification for the non-self-dual S′ row

An equivalence can interchange the two generators. Their diagonal
coefficients agree, so even unmarked tensor equivalence detects the
phase. Conversely equality of phases gives an equivalence with the
specified action on all simple objects.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.SPrime
open CategoryTheory MonoidalCategory FSymbol TensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

abbrev rule := Model.evenPartSPrime.table
abbrev laws := Model.evenPartSPrime.table_laws

abbrev Presentation (C : Type*) [Category* C] [FusionCategory ℂ C] :=
  NormalForm ℂ allows 0 (fun z : Phase => Symbols.symbol z) C

def TensorModel.presentation (z : Phase) : Presentation (TensorModel z) :=
  ⟨basis z,Iso.refl _,unital z,generates z,z,associator z⟩

variable {C D : Type*} [Category* C] [FusionCategory ℂ C] [Category* D] [FusionCategory ℂ D]

theorem Presentation.tensor_iff (P : Presentation C) (Q : Presentation D) :
    IsTensorEquivalent ℂ C D ↔ P.parameter = Q.parameter := by
  refine ⟨fun h => ?_,P.tensor Q⟩
  obtain ⟨E,m,ad,lin⟩ := (isTensorEquivalent_iff _ _ _).mp h
  obtain ⟨f,obj,t⟩ := P.basis.label_change Q.basis P.generates Q.generates E
  have u (a b c) : allows a b c ↔ allows (f a) (f b) (f c) := by
    have r := t a b c
    rw [P.basis.multiplicity, Q.basis.multiplicity] at r
    constructor
    · intro x
      by_contra y
      rw [ite_eq_left x, ite_eq_right y] at r
      exact zero_ne_one r
    · intro x
      by_contra y
      rw [ite_eq_left x, ite_eq_right y] at r
      exact one_ne_zero r
  obtain ⟨i,j⟩ := FreeInvolution.label_images true f u
  have v := P.map_cube Q E.functor f u obj 2 1
  change Symbols.symbol P.parameter 2 2 2 1 2 2 =
    Symbols.symbol Q.parameter (f 2) (f 2) (f 2) (f 1) (f 2) (f 2) at v
  rw [i,Symbols.cube _ 2,Symbols.cube _ _ j] at v
  exact Subtype.ext (neg_injective v)

theorem tensor_models_iff (z w : Phase) :
    IsTensorEquivalent ℂ (TensorModel z) (TensorModel w) ↔ z = w :=
  (TensorModel.presentation z).tensor_iff (TensorModel.presentation w)

variable (e : Label ≃ SimpleClass C) (h : categoryTable ℂ e = rule)

include h in
theorem presentation :
    ∃ P : Presentation C, P.basis.X = fun i => (e i).rep := by
  obtain ⟨R,ε,u,g,r,a⟩ := FreeInvolution.unital_basis true e h
  obtain ⟨z,l,m,s⟩ := Admissible.normalForm a
  exact ⟨NormalForm.ofGauge (family := fun z : Phase => Symbols.symbol z) R u g z m s,r⟩

/-- The phase extracted from any prescribed numbering. -/
def parameter : Phase := (presentation e h).choose.parameter

theorem model_iff (z : Phase) :
    IsTensorEquivalent ℂ C (TensorModel z) ↔ parameter e h = z :=
  (presentation e h).choose.tensor_iff (TensorModel.presentation z)

include h in
theorem existsUnique_model : ∃! z : Phase, IsTensorEquivalent ℂ C (TensorModel z) :=
  ⟨parameter e h,(model_iff e h _).mpr rfl,fun z p => ((model_iff e h z).mp p).symm⟩

theorem parameter_model (z : Phase) : parameter (TensorModel.labels z) (TensorModel.table z) = z :=
  (model_iff _ _ z).mp ((tensor_models_iff z z).mpr rfl)

variable (f : Label ≃ SimpleClass D) (g : categoryTable ℂ f = rule)

theorem tensor_iff :
    IsTensorEquivalent ℂ C D ↔ parameter e h = parameter f g :=
  (presentation e h).choose.tensor_iff (presentation f g).choose

theorem tensor_labels (same : parameter e h = parameter f g) :
    ∃ E : C ≌ D, E.functor.Linear ℂ ∧ Nonempty E.functor.Monoidal ∧
      ∀ i, Nonempty (E.functor.obj (e i).rep ≅ (f i).rep) := by
  obtain ⟨E,l,m,r⟩ := (presentation e h).choose.tensor_equivalence (presentation f g).choose same
  rw [(presentation e h).choose_spec,(presentation f g).choose_spec] at r
  exact ⟨E,l,m,r⟩

end CatLib.RankFour.SPrime

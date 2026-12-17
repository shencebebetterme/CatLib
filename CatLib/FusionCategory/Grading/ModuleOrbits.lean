/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 05:07:33 +08:00
-/
module

public import CatLib.FusionCategory.Grading.Strong
public import CatLib.FusionCategory.ModuleComponent
public import CatLib.TensorCategory.Module.RestrictAction

/-! # Graded translation of module components

The group acts on the actual indecomposable components of the restriction
to the neutral category, before identifying equivalent components. Here
faithfulness suffices. See Galindo, *Clifford theory for tensor categories*, §4.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
    [Fintype (SimpleClass C)] {G : Type*} [Group G] (γ : FusionGrading k C G)
open MonoidalLeftAction
open scoped MonoidalLeftAction
attribute [local instance] Abelian.hasFiniteBiproducts
variable {M : Type*} [Category* M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k] (ss : ∀ m : M, IsFiniteSemisimple m)

/-- Reachability by an object of degree `g`. -/
def Translates (g : G) (i j : SimpleClass M) : Prop :=
  ∃ (X : C), γ.component k C g X ∧ ∃ f : X ⊙ₗ i.rep ⟶ j.rep, Epi f

namespace Translates
variable {γ} {i j l : SimpleClass M} {g h : G}

omit [Linear k M] [LinearModuleCategory C M k] in
theorem refl (i : SimpleClass M) : γ.Translates 1 i i :=
  ⟨𝟙_ C, (γ.component k C 1).prop_unit, (λₗ[C] i.rep).hom, inferInstance⟩

include ss

omit [Linear k M] [LinearModuleCategory C M k] in
theorem trans (a : γ.Translates g i j) (b : γ.Translates h j l) : γ.Translates (h*g) i l := by
  obtain ⟨X, hx, f, hf⟩ := a
  obtain ⟨Y, hy, p, hp⟩ := b
  let := (ss _).isSplitEpi f
  exact ⟨Y ⊗ X, γ.tensor_support hy hx, (αₗ Y X i.rep).hom ≫ (actionLeft M Y).map f ≫ p,
    inferInstance⟩

theorem symm (a : γ.Translates g i j) : γ.Translates g⁻¹ j i := by
  obtain ⟨X, hx, f, hf⟩ := a
  let := (ss _).isSplitEpi f
  let e := (actionDualAdjunction M X (Xᘁ)).homEquiv j.rep i.rep
  have nz : e.symm (section_ f) ≠ 0 := by
    intro z
    have eq := e.apply_symm_apply (section_ f)
    rw [z] at eq
    unfold e at eq
    rw [Adjunction.homEquiv_unit, Functor.map_zero, comp_zero] at eq
    exact id_nonzero j.rep ((IsSplitEpi.id f).symm.trans (by rw [← eq, zero_comp]))
  exact ⟨Xᘁ, γ.rightDual_support hx, _, epi_of_nonzero_to_simple nz⟩

theorem unique (a : γ.Translates g i j) (b : γ.Translates g i l) : γ.Translates 1 j l := by
  simpa using (a.symm ss).trans ss b

theorem total (hf : γ.IsFaithful) (g : G) (i : SimpleClass M) : ∃ j, γ.Translates g i j := by
  obtain ⟨a, ha⟩ := hf g
  let X := a.rep
  let := FusionCategory.simpleUnit (C := C) k
  let := (coevaluation_mono_evaluation_epi X (Xᘁ : C) (id_nonzero _)).2
  let F := actionRight C i.rep
  let p := (αₗ (Xᘁ : C) X i.rep).inv ≫ F.map (ε_ X (Xᘁ : C)) ≫ (λₗ[C] i.rep).hom
  obtain ⟨n, v, ⟨e⟩⟩ := (ss (X ⊙ₗ i.rep)).exists_rep_decomposition
  have ne : Nonempty (Fin n) := by
    by_contra! he
    have z : IsZero (X ⊙ₗ i.rep) := by
      apply (IsZero.iff_id_eq_zero _).mpr
      apply (cancel_mono e.hom).mp
      exact biproduct.hom_ext _ _ (fun j => isEmptyElim j)
    have z' := (actionLeft M (Xᘁ : C)).map_isZero z
    apply id_nonzero i.rep
    exact (cancel_epi p).mp (z'.eq_of_src _ _)
  obtain ⟨t⟩ := ne
  exact ⟨v t, X, (γ.component_simple_rep g a).mpr ha, e.hom ≫ biproduct.π _ t, inferInstance⟩

omit ss in
theorem exists_degree (a : j ∈ simpleActionOrbit C i) : ∃ g, γ.Translates g i j := by
  obtain ⟨X, f, hf⟩ := a
  let F := actionRight C i.rep
  let : F.Additive := Functor.additive_of_preserves_binary_products _
  by_contra! h
  have z : f = 0 := by
    apply Semisimple.map_ext_simple F (IsMultifusionCategory.semisimple (k := k) X)
    intro t b
    rw [comp_zero]
    by_contra ne
    exact h (γ.degree t) ⟨t.rep, (γ.component_simple_rep _ _).mpr rfl, _, epi_of_nonzero_to_simple ne⟩
  exact id_nonzero j.rep ((cancel_epi f).mp (by rw [z, zero_comp, zero_comp]))

end Translates

/-- Actual components of the restriction, with no quotient by module equivalence. -/
def orbitSetoid : Setoid (SimpleClass M) where
  r := γ.Translates 1
  iseqv := ⟨Translates.refl, fun a => by simpa using a.symm ss,
    fun a b => by simpa using a.trans ss b⟩

abbrev Orbits := Quotient (γ.orbitSetoid ss)

/-- The component containing the simple `i`. -/
abbrev orbit (i : SimpleClass M) : γ.Orbits ss := Quotient.mk _ i

theorem orbit_eq (i j : SimpleClass M) : γ.orbit ss i = γ.orbit ss j ↔ γ.Translates 1 i j :=
  Quotient.eq

variable (hf : γ.IsFaithful)

def translate (g : G) : γ.Orbits ss → γ.Orbits ss :=
  Quotient.lift (fun i => γ.orbit ss (Translates.total ss hf g i).choose) (by
    intro i j a
    change γ.Translates 1 i j at a
    apply (γ.orbit_eq ss _ _).mpr
    apply (Translates.total ss hf g i).choose_spec.unique ss
    simpa using a.trans ss (Translates.total ss hf g j).choose_spec)

theorem translate_eq (g : G) (i j : SimpleClass M) :
    γ.translate ss hf g (γ.orbit ss i) = γ.orbit ss j ↔ γ.Translates g i j := by
  rw [translate, Quotient.lift_mk, orbit_eq]
  have a := (Translates.total ss hf g i).choose_spec
  exact ⟨fun b => by simpa using a.trans ss b, a.unique ss⟩

/-- Degree translation is a group action on neutral components. -/
@[instance_reducible] def orbitAction : MulAction G (γ.Orbits ss) where
  smul := γ.translate ss hf
  one_smul := Quotient.ind fun i => (γ.translate_eq ss hf 1 i i).mpr (.refl i)
  mul_smul g h := Quotient.ind fun i => by
    obtain ⟨j, a⟩ := Translates.total ss hf h i
    obtain ⟨l, b⟩ := Translates.total ss hf g j
    change γ.translate ss hf (g*h) (γ.orbit ss i) = γ.translate ss hf g (γ.translate ss hf h (γ.orbit ss i))
    rw [(γ.translate_eq ss hf h i j).mpr a, (γ.translate_eq ss hf g j l).mpr b]
    exact (γ.translate_eq ss hf _ _ _).mpr (a.trans ss b)

theorem orbit_pretransitive (irr : IsIndecomposableSemisimpleAction (C := C) (M := M)) :
    letI := γ.orbitAction ss hf
    MulAction.IsPretransitive G (γ.Orbits ss) := by
  let := γ.orbitAction ss hf
  constructor
  refine Quotient.ind fun i => Quotient.ind fun j => ?_
  obtain ⟨g, a⟩ := Translates.exists_degree (γ := γ) (i := i) (j := j) (irr.exists_translate_epi ss i j)
  exact ⟨g, (γ.translate_eq ss hf g i j).mpr a⟩

end CatLib.FusionGrading

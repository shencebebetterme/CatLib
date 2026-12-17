/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 05:24:25 +08:00
-/
module

public import CatLib.FusionCategory.Grading.CliffordInduction
public import CatLib.FusionCategory.Grading.ComponentBimodule
public import CatLib.TensorCategory.Module.RestrictedEvaluation

/-! # Translating neutral submodules with homogeneous objects -/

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
attribute [local instance] SubcategoryAction.left SubcategoryAction.submodule neutralFusionCategory
local notation "D" => FusionGrading.component k C γ 1
local notation "S" i:max => simpleActionOrbit (γ.Component 1) i

/-- The neutral component through `i`, as a full subcategory of the module category. -/
abbrev neutralSupport (_ss : ∀ m : M, IsFiniteSemisimple m) (i : SimpleClass M) : ObjectProperty M :=
  simpleSupport (S i)

local notation "N" i:max => neutralSupport γ ss i

omit [Linear k M] [LinearModuleCategory C M k] in
theorem neutral_orbit (i j : SimpleClass M) : j ∈ S i ↔ γ.Translates 1 i j := by
  constructor
  · rintro ⟨X,f,hf⟩
    exact ⟨X.obj,X.property,f,hf⟩
  · rintro ⟨X,hx,f,hf⟩
    exact ⟨⟨X,hx⟩,f,hf⟩

theorem neutralLinear : LinearModuleCategory (γ.Component 1) M k := by
  obtain ⟨l,r⟩ := γ.componentExact 1
  exact SubcategoryAction.linear (D) M k

instance neutralStable (i : SimpleClass M) : SubcategoryAction.Stable (D) (N i) := by
  let := γ.neutralLinear (M := M)
  exact ⟨(simpleActionOrbit.stable (C := γ.Component 1) ss i).action_closed ss⟩

variable {γ} {g : G} {i j : SimpleClass M}

/-- Every object of `C_g` carries the component through `i` into that through `j`. -/
theorem Translates.action (a : γ.Translates g i j) {X : C} {n : M}
    (hx : γ.component k C g X) (hn : (N i) n) : (N j) (X ⊙ₗ n) := by
  rintro l ⟨f,hf⟩
  obtain ⟨r,v,⟨e⟩⟩ := (ss n).exists_rep_decomposition
  let F := actionLeft M X
  let p := F.mapIso e ≪≫ F.mapBiproduct (fun t => (v t).rep)
  apply (γ.neutral_orbit j l).mpr
  by_contra bad
  apply hf
  apply (cancel_mono p.hom).mp
  apply biproduct.hom_ext
  intro t
  rw [zero_comp, zero_comp]
  by_contra ne
  let b := (γ.neutral_orbit i (v t)).mp (simpleSupport.mem_of_decomposition (S i) hn v e t)
  let q := (f ≫ p.hom) ≫ biproduct.π _ t
  let E := (actionDualAdjunction M X (Xᘁ)).homEquiv l.rep (v t).rep
  have z : E.symm q ≠ 0 := by
    intro z
    have eq := E.apply_symm_apply q
    rw [z] at eq
    unfold E at eq
    rw [Adjunction.homEquiv_unit, Functor.map_zero, comp_zero] at eq
    exact ne eq.symm
  have c : γ.Translates g⁻¹ l (v t) :=
    ⟨Xᘁ, γ.rightDual_support hx, _, epi_of_nonzero_to_simple z⟩
  exact bad (a.unique ss (by simpa using b.trans ss (c.symm ss)))

/-- Any fixed nonzero object in degree `g` suffices for retract density. -/
theorem Translates.dense (a : γ.Translates g i j) (hf : γ.IsFaithful) (p : (N j).FullSubcategory) :
    ∃ (X : γ.Component g) (n : (N i).FullSubcategory),
      Nonempty (Retract p.obj (X.obj ⊙ₗ n.obj)) := by
  obtain ⟨t,ht⟩ := hf g
  let X := t.rep
  have hx := (γ.component_simple_rep g t).mpr ht
  let n : (N i).FullSubcategory := ⟨(Xᘁ : C) ⊙ₗ p.obj,
    (a.symm ss).action ss (γ.rightDual_support hx) p.property⟩
  let := FusionCategory.simpleUnit (C := C) k
  let := (coevaluation_mono_evaluation_epi X (Xᘁ : C) (id_nonzero _)).1
  let := FusionCategory.projective k (𝟙_ C)
  let := injective_of_projective (𝟙_ C)
  let f := η_ X (Xᘁ : C)
  let r : Retract (𝟙_ C) (X ⊗ Xᘁ) := ⟨f, Injective.factorThru (𝟙 _) f, Injective.comp_factorThru ..⟩
  exact ⟨⟨X,hx⟩, n, ⟨((Retract.ofIso (λₗ[C] p.obj).symm).trans (r.map (actionRight C p.obj))).trans
    (Retract.ofIso (αₗ X (Xᘁ : C) p.obj))⟩⟩

end CatLib.FusionGrading

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 05:13:35 +08:00
-/
module

public import CatLib.FusionCategory.Grading.ModuleOrbits
public import CatLib.FusionCategory.Grading.SolvableTower
public import CatLib.FusionCategory.ModuleInduction

/-! # Clifford theory for a subgroup of the grading group

The indecomposable component of the restricted module category generated
by a simple is supported exactly on the subgroup orbit of its neutral
component. Its ambient internal Homs have degrees in the subgroup as
soon as the subgroup contains the stabilizer of that component.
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
attribute [local instance] SubcategoryAction.left ClosedSimpleClasses.fusionCategory
variable (H : Subgroup G)
local notation "D" => ClosedSimpleClasses.property (subgroupLabels γ H)
local notation "A" => ClosedSimpleClasses.Category (subgroupLabels γ H)

/-- The restriction to `C_H` is a linear module category. -/
theorem subgroupLinear : LinearModuleCategory (A) M k := by
  obtain ⟨l,r⟩ := (γ.subgroupLabels H).exactInclusion
  exact SubcategoryAction.linear (D) M k

/-- Simple objects in the restricted component through `i` are exactly those
in the sum of the degree translates indexed by `H`. -/
theorem subgroup_orbit (i j : SimpleClass M) :
    j ∈ simpleActionOrbit (A) i ↔ ∃ g ∈ H, γ.Translates g i j := by
  constructor
  · rintro ⟨X, f, hf⟩
    let F := actionRight C i.rep
    let : F.Additive := Functor.additive_of_preserves_binary_products _
    change F.obj X.obj ⟶ j.rep at f
    by_contra! h
    have z : f = 0 := by
      apply Semisimple.map_ext_simple F (IsMultifusionCategory.semisimple (k := k) X.obj)
      intro t b
      rw [comp_zero]
      by_contra ne
      have hb : b ≠ 0 := fun z => ne (by rw [z, Functor.map_zero, zero_comp])
      exact h (γ.degree t) (X.property t ⟨b,hb⟩)
        ⟨t.rep, (γ.component_simple_rep _ _).mpr rfl, _, epi_of_nonzero_to_simple ne⟩
    exact id_nonzero j.rep ((cancel_epi f).mp (by rw [z, zero_comp, zero_comp]))
  · rintro ⟨g,hg,X,hx,f,hf⟩
    exact ⟨⟨X, fun a ha => show γ.degree a ∈ H from (hx a ha).symm ▸ hg⟩, f, hf⟩

/-- The stabilizer of an actual component, before quotienting by equivalence. -/
def inertia (i : SimpleClass M) : Subgroup G where
  carrier := {g | γ.Translates g i i}
  one_mem' := Translates.refl i
  mul_mem' := fun a b => Translates.trans ss b a
  inv_mem' := fun a => Translates.symm ss a

theorem inertia_eq (hf : γ.IsFaithful) (i : SimpleClass M) :
    letI := γ.orbitAction ss hf
    γ.inertia ss i = MulAction.stabilizer G (γ.orbit ss i) := by
  let := γ.orbitAction ss hf
  exact SetLike.ext fun g => (γ.translate_eq ss hf g i i).symm

variable {γ H}
theorem degree_mem_of_translate {i j l : SimpleClass M} (le : γ.inertia ss i ≤ H)
    (hj : j ∈ simpleActionOrbit (A) i) (hl : l ∈ simpleActionOrbit (A) i)
    {g : G} (a : γ.Translates g j l) : g ∈ H := by
  obtain ⟨x,hx,b⟩ := (γ.subgroup_orbit H _ _).mp hj
  obtain ⟨y,hy,c⟩ := (γ.subgroup_orbit H _ _).mp hl
  have e : y⁻¹ * (g * x) ∈ H := le ((b.trans ss a).trans ss (c.symm ss))
  simpa using H.mul_mem (H.mul_mem hy e) (H.inv_mem hx)

local notation "S" i:max => simpleActionOrbit (A) i

/-- No degrees outside `H` occur in the ambient internal Hom of two
objects of the restricted component. -/
theorem internalHom_mem {i : SimpleClass M} (le : γ.inertia ss i ≤ H)
    {n q : M} (hn : simpleSupport (S i) n) (hq : simpleSupport (S i) q)
    {X : C} (w : ModuleInternalHom C n q X) : (D) X := by
  rintro t ⟨f,hf⟩
  change γ.degree t ∈ H
  by_contra h
  have zero : w.homEquiv f = (0 : t.rep ⊙ₗ n ⟶ q) := by
    apply Semisimple.map_ext_simple (actionLeft M t.rep) (ss n)
    intro j b
    rw [comp_zero]
    by_cases hb : b = 0
    · rw [hb, Functor.map_zero, zero_comp]
    obtain ⟨r,v,⟨e⟩⟩ := (ss q).exists_rep_decomposition
    apply (cancel_mono e.hom).mp
    apply biproduct.hom_ext
    intro u
    rw [zero_comp, zero_comp]
    by_contra ne
    exact h (degree_mem_of_translate ss le (hn j ⟨b,hb⟩)
      (simpleSupport.mem_of_decomposition (S i) hq v e u)
      ⟨t.rep, (γ.component_simple_rep _ _).mpr rfl, _, epi_of_nonzero_to_simple ne⟩)
  apply hf
  apply w.homEquiv.injective
  rw [zero]
  let : (actionRight C n).Additive := Functor.additive_of_preserves_binary_products _
  exact (ModuleInternalHom.homEquiv_zero (P := t.rep) w).symm

end CatLib.FusionGrading

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:41:49 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Quotient
public import CatLib.TensorCategory.Pivotal.TraceIdeal
public import CatLib.TensorCategory.Pivotal.Hierarchy
public import CatLib.TensorCategory.QuantumTraceLaws

/-! # The spherical quotient

Barrett–Westbury, *Spherical categories*, Theorem 2.9. First descend duals and
pivots through any tensor-stable congruence. For the trace relation the induced
pivotal trace detects every nonzero morphism by composition with a return map.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false

namespace TensorStable
variable {C : Type*} [Category* C] [MonoidalCategory C] (r : HomRel C)
  [Congruence r] [TensorStable r]
local notation "Q" => CategoryTheory.Quotient r
local notation "F" => CategoryTheory.Quotient.functor r

/-- The projected cup and cap `[η], [ε]` still satisfy both triangle identities. -/
@[instance_reducible] def projectPairing {X Y : C} (a : ExactPairing X Y) :
    ExactPairing ((F).obj X) ((F).obj Y) where
  coevaluation' := (F).map a.coevaluation'
  evaluation' := (F).map a.evaluation'
  coevaluation_evaluation' := congrArg (F).map a.coevaluation_evaluation'
  evaluation_coevaluation' := congrArg (F).map a.evaluation_coevaluation'

instance quotientRightRigid [RightRigidCategory C] : RightRigidCategory Q where
  rightDual X := { rightDual := ⟨X.asᘁ⟩, exact := projectPairing r HasRightDual.exact }

instance quotientLeftRigid [LeftRigidCategory C] : LeftRigidCategory Q where
  leftDual X := { leftDual := ⟨ᘁ(X.as)⟩, exact := projectPairing r HasLeftDual.exact }

instance quotientRigid [RigidCategory C] : RigidCategory Q where

variable [RightRigidCategory C] (p : PivotalStructure C)

/-- The descended pivot has components `[p_X] : [X] ≅ [Xᘁᘁ]`. -/
def projectPivot : PivotalStructure Q where
  iso := NatIso.ofComponents (fun X => (F).mapIso (p.iso.app X.as)) (by
    rintro _ _ ⟨f⟩
    exact congrArg (F).map (p.iso.hom.naturality f))
  tensor X Y := congrArg (F).map (p.tensor X.as Y.as)

/-- Closing after projection gives the class of the original trace. -/
theorem projectPivot_trace {X : C} (f : X ⟶ X) :
    (projectPivot r p).leftTrace ((F).map f) = (F).map (p.leftTrace f) := rfl

/-- The quotient pivot satisfies `trₗ [f] = trᵣ [f]` if the original one does. -/
theorem projectPivot_spherical (h : p.IsTraceSpherical) :
    (projectPivot r p).IsTraceSpherical := by
  rintro _ ⟨f⟩
  exact congrArg (F).map (h f)

end TensorStable

section Linear
variable {k : Type*} [Field k] {C : Type*} [Category* C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  {V : Type*} [AddCommGroup V] [Module k V] (t : CyclicTrace k C V)
  [TensorStable t.relation]

instance CyclicTrace.monoidalPreadditive : MonoidalPreadditive t.Quot where
  whiskerLeft_zero {X Y Z} := congrArg t.project.map
    (MonoidalPreadditive.whiskerLeft_zero (X := X.as) (Y := Y.as) (Z := Z.as))
  zero_whiskerRight {X Y Z} := congrArg t.project.map
    (MonoidalPreadditive.zero_whiskerRight (X := X.as) (Y := Y.as) (Z := Z.as))
  whiskerLeft_add := by
    rintro X _ _ ⟨f⟩ ⟨g⟩
    exact congrArg t.project.map (MonoidalPreadditive.whiskerLeft_add (X := X.as) f g)
  add_whiskerRight := by
    rintro X _ _ ⟨f⟩ ⟨g⟩
    exact congrArg t.project.map (MonoidalPreadditive.add_whiskerRight (X := X.as) f g)

instance CyclicTrace.monoidalLinear : MonoidalLinear k t.Quot where
  whiskerLeft_smul := by
    rintro X _ _ a ⟨f⟩
    exact congrArg t.project.map (MonoidalLinear.whiskerLeft_smul X.as a f)
  smul_whiskerRight := by
    rintro a _ _ ⟨f⟩ X
    exact congrArg t.project.map (MonoidalLinear.smul_whiskerRight a f X.as)

end Linear

namespace PivotalStructure

/-- The trace on the tensor unit is the identity on its entire endomorphism
ring, including when `End (𝟙_ C)` is larger than the field of scalars. -/
theorem leftTrace_on_unit {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
    (p : PivotalStructure C) (a : 𝟙_ C ⟶ 𝟙_ C) : p.leftTrace a = a := by
  rw [leftTrace, pivotalEndTrace, pivotal_unit_component]
  refine (leftQuantumTrace_of_pairings (exactPairingUnit (C := C))
    exactPairingUnit a).trans ?_
  change (ρ_ (𝟙_ C)).inv ≫ a ▷ (𝟙_ C) ≫ (ρ_ (𝟙_ C)).hom = _
  simp

variable (k : Type*) [Field k] {C : Type*} [Category* C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] (p : PivotalStructure C) (hs : p.IsTraceSpherical)
local notation "T" => p.cyclicTrace k

include hs in
/-- Sphericity makes equality of every closure stable under both whiskerings. -/
theorem trace_tensorStable : TensorStable (T).relation where
  left := by
    intro X Y Z f g h a
    have fg : f - g ∈ (T).radical Y Z := by
      intro u
      rw [Preadditive.sub_comp, map_sub, sub_eq_zero]
      exact h u
    have u := p.tensor_radical k hs (𝟙 X) fg a
    rw [id_tensorHom, show X ◁ (f - g) = X ◁ f - X ◁ g from (tensorLeft X).map_sub,
      Preadditive.sub_comp,
      map_sub, sub_eq_zero] at u
    exact u
  right := by
    intro Y Z f g X h a
    have fg : f - g ∈ (T).radical Y Z := by
      intro u
      rw [Preadditive.sub_comp, map_sub, sub_eq_zero]
      exact h u
    have u := p.radical_tensor k fg (𝟙 X) a
    rw [tensorHom_id, show (f - g) ▷ X = f ▷ X - g ▷ X from (tensorRight X).map_sub,
      Preadditive.sub_comp,
      map_sub, sub_eq_zero] at u
    exact u

include hs in
/-- The quotient carries the projected pivot and both projected duals.
Use `letI := p.sphericalQuotient k hs` to select the spherical structure. -/
@[instance_reducible] def sphericalQuotient : SphericalCategory (T).Quot := by
  letI := p.trace_tensorStable k hs
  exact { pivotal := TensorStable.projectPivot _ p,
          traceSpherical := TensorStable.projectPivot_spherical _ p hs }

include hs in
/-- Nondegeneracy for the actual spherical trace on the quotient:
if every closing `tr (f ≫ g)` is zero then `f = 0`. -/
theorem sphericalQuotient_nondegenerate :
    letI := p.sphericalQuotient k hs
    ∀ {A B : (T).Quot} (f : A ⟶ B),
      (∀ g : B ⟶ A, SphericalCategory.trace (f ≫ g) = 0) → f = 0 := by
  let := p.trace_tensorStable k hs
  rintro ⟨X⟩ ⟨Y⟩ ⟨f⟩ h
  apply ((T).map_zero_iff f).mpr
  intro g
  have eq : (T).project.map (p.leftTrace (f ≫ g)) = 0 := h ((T).project.map g)
  have u := ((T).map_zero_iff _).mp eq (𝟙 _)
  rw [Category.comp_id] at u
  change p.leftTrace (f ≫ g) = 0
  change p.leftTrace (p.leftTrace (f ≫ g)) = 0 at u
  rwa [leftTrace_on_unit] at u

end PivotalStructure
end CatLib

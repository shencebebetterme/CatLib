/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 16:02:27 +08:00
-/
module

public import CatLib.TensorCategory.QuantumTraceLaws
public import CatLib.TensorCategory.Pivotal.Trace
public import CatLib.CategoryTheory.Abelian.Fitting

/-! # Spherical traces on objects of finite length (EGNO 4.7.15)

Subtract a scalar so the remaining endomorphism has proper image.
Cyclicity reduces the two traces of this difference to that shorter
object. No splitting or semisimplicity hypothesis is required.
-/

@[expose] public section
noncomputable section
namespace CatLib.PivotalStructure
open CategoryTheory MonoidalCategory Limits FusionCenter
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  (p : PivotalStructure C)

attribute [local instance 2000] RightRigidCategory.rightDual

/-- The canonical unit comparison has trace one for every pivot. -/
theorem dim_unit : p.dim (𝟙_ C) = 1 := by
  apply End.ext
  rw [dim, pivotal_unit_component]
  have h := leftQuantumTrace_of_pairings (exactPairingUnit (C := C)) exactPairingUnit
    (𝟙 (𝟙_ C))
  dsimp only at h
  rw [Category.id_comp] at h
  refine h.trans ?_
  change (ρ_ (𝟙_ C)).inv ≫ 𝟙 (𝟙_ C) ▷ (𝟙_ C) ≫ (ρ_ (𝟙_ C)).hom = 𝟙 _
  simp

/-- The right pivotal trace is cyclic across different objects. -/
theorem rightTrace_cyclic {X Y : C} (a : X ⟶ Y) (b : Y ⟶ X) :
    p.rightTrace (a ≫ b) = p.rightTrace (b ≫ a) := by
  rw [rightTrace_eq_leftTrace_mate, rightTrace_eq_leftTrace_mate, comp_rightAdjointMate,
    comp_rightAdjointMate]
  exact pivotalEndTrace_cyclic p _ _

section LocallyFinite
variable (k : Type*) [Field k] [IsAlgClosed k] [Abelian C] [Linear k C]
  [LocallyFinite k C] [MonoidalPreadditive C] [MonoidalLinear k C]

include k in
private theorem trace_equal_of_series (h : p.IsSpherical) {X : C}
    (s : ObjectCompositionSeries X) (f : X ⟶ X) : p.leftTrace f = p.rightTrace f := by
  have dim : p.leftTrace (𝟙 X) = p.rightTrace (𝟙 X) := by
    simpa only [leftTrace_id, rightTrace_id] using congrArg End.asHom (h X)
  by_cases z : IsZero X
  · rw [z.eq_of_src f (𝟙 X)]
    exact dim
  have : Nontrivial (X ⟶ X) := nontrivial_of_ne _ _ (mt (IsZero.iff_id_eq_zero X).mpr z)
  have : Nontrivial (End X) := (End.homEquiv (X := X)).nontrivial
  have : FiniteDimensional k (End X) := End.linearEquiv.symm.finiteDimensional
  obtain ⟨c, hc⟩ := spectrum.nonempty_of_isAlgClosed_of_finiteDimensional k (End.of f)
  rw [spectrum.mem_iff, IsUnit.sub_iff, isUnit_iff_isIso, Algebra.algebraMap_eq_smul_one,
    End.sub_asHom, End.smul_asHom, End.one_asHom] at hc
  let g := f - c • 𝟙 X
  have proper : ¬ IsIso (image.ι g) := by
    intro iso
    have : Epi g := by rw [← image.fac g]; infer_instance
    exact hc (HasFiniteLength.isIso_of_epi ⟨s⟩ g)
  obtain ⟨t, shorter⟩ := s.exists_shorter_of_mono _ proper
  have eq : p.leftTrace g = p.rightTrace g := by
    rw [← image.fac g, rightTrace_cyclic]
    exact (pivotalEndTrace_cyclic p _ _).trans
      (trace_equal_of_series h t (image.ι g ≫ factorThruImage g))
  have scalar : p.leftTrace (c • 𝟙 X) = p.rightTrace (c • 𝟙 X) := by
    simpa [leftTrace, pivotalEndTrace, leftQuantumTrace, rightTrace,
      Linear.smul_comp, Linear.comp_smul] using congrArg (c • ·) dim
  rw [show f = g + c • 𝟙 X by exact (sub_add_cancel _ _).symm]
  refine Eq.trans ?_ ((congrArg₂ (· + ·) eq scalar).trans ?_)
  · simp [leftTrace, pivotalEndTrace, leftQuantumTrace, Preadditive.add_comp, Preadditive.comp_add]
  · simp [rightTrace, Preadditive.add_comp, Preadditive.comp_add]
termination_by s.length

include k in
/-- The dimension criterion implies equality of the two traces on all
endomorphisms in any locally finite category over an algebraically closed field. -/
theorem isTraceSpherical_of_locallyFinite (h : p.IsSpherical) : p.IsTraceSpherical := by
  intro X f
  exact p.trace_equal_of_series k h (LocallyFinite.finite_length (k := k) X).some f

include k in
theorem isTraceSpherical_iff_of_locallyFinite : p.IsTraceSpherical ↔ p.IsSpherical :=
  ⟨fun h => h.isSpherical, p.isTraceSpherical_of_locallyFinite k⟩

end LocallyFinite
end CatLib.PivotalStructure

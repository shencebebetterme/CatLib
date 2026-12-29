/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 13:35:50 +08:00
-/
module

public import CatLib.TensorCategory.Module.TraceForm.Module
public import CatLib.TensorCategory.Pivotal.SimpleTrace
public import CatLib.CategoryTheory.Semisimple.CommutativeEnd
public import CatLib.CategoryTheory.Abelian.FiniteProjectiveGenerator

/-! # Simple modules over a nondegenerate algebra have nonzero dimension -/

@[expose] public section
noncomputable section
namespace CatLib.FrobeniusPairing
open CategoryTheory Limits MonoidalCategory MonObj FusionCenter
set_option backward.isDefEq.respectTransparency false
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
  {A : C} [MonObj A] (p : PivotalStructure C)

include k in
theorem trace_witness (X : C) (nz : ¬ IsZero X) :
    ∃ g : X ⟶ X, p.leftTrace g ≠ 0 := by
  obtain ⟨V,s,i,mi⟩ := (LocallyFinite.finite_length (k := k) X).exists_simple_mono nz
  have n : i ≠ 0 := by
    intro z
    exact id_nonzero V ((cancel_mono i).mp (by rw [Category.id_comp,zero_comp]; exact z))
  obtain ⟨q,w⟩ := (IsMultifusionCategory.semisimple (k := k) X).simple_map_retract n
  refine ⟨q ≫ i,?_⟩
  rw [show p.leftTrace (q ≫ i) = p.leftTrace (i ≫ q) from pivotalEndTrace_cyclic p q i,
    w,PivotalStructure.leftTrace_id]
  intro zero
  apply simple_leftQuantumTrace_ne_zero k V (p.iso.app V)
  exact congrArg End.of zero

include k in
/-- No sphericity, simplicity of the algebra or positivity is required. -/
theorem module_dimension (h : Nondegenerate p A) (M : RightModules A) [Simple M] :
    (p.dim M.A).asHom ≠ 0 := by
  have nz : ¬ IsZero M.A := by
    intro z
    apply id_nonzero M
    apply Monad.Algebra.Hom.ext
    exact z.eq_of_src _ _
  obtain ⟨g,t⟩ := trace_witness k p M.A nz
  let := RightModules.finiteAbelian_of_preservesFiniteColimits k A
  obtain ⟨a,e⟩ := endomorphism_simple_eq_smul_id k (project h M g)
  have eq : a • 𝟙 M.A = (project h M g).f := congrArg Monad.Algebra.Hom.f e
  intro z
  apply t
  rw [← project_trace h M g,← eq]
  have w : p.leftTrace (𝟙 M.A) = 0 := (p.leftTrace_id M.A).trans z
  simpa [PivotalStructure.leftTrace,pivotalEndTrace,leftQuantumTrace] using
    congrArg (a • ·) w

end CatLib.FrobeniusPairing

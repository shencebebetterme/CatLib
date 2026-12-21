/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 13:37:28 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.TraceRadical
public import CatLib.CategoryTheory.Abelian.CompositionFactors
public import Mathlib.LinearAlgebra.Trace

/-! # Traces of pre- and postcomposition on Hom spaces between covers -/

@[expose] public section
noncomputable section
namespace CatLib.ProjectiveTrace
open CategoryTheory Limits Category
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 680000
universe u
variable (k : Type u) [Field k] {C : Type (u+1)} [Category.{u} C] [Abelian C]
    [Linear k C] [FiniteAbelianCategory k C]

variable {X Y : C}

def sandwich (a : X ⟶ X) (b : Y ⟶ Y) : Module.End k (X ⟶ Y) :=
  Linear.leftComp k Y a ∘ₗ Linear.rightComp k X b

omit [FiniteAbelianCategory k C] in
@[simp] theorem sandwich_apply (a : X ⟶ X) (b : Y ⟶ Y) (f : X ⟶ Y) :
    sandwich k a b f = a ≫ f ≫ b := rfl

def sourceTrace (b : Y ⟶ Y) : CyclicTrace k C k where
  tr X := (LinearMap.trace k _).comp
    (show (X ⟶ X) →ₗ[k] Module.End k (X ⟶ Y) from
      { toFun := fun a => sandwich k a b
        map_add' := fun _ _ => LinearMap.ext fun _ => Preadditive.add_comp ..
        map_smul' := fun _ _ => LinearMap.ext fun _ => Linear.smul_comp .. })
  cyclic {X Z} f g := by
    let u := Linear.leftComp k Y g
    let v := Linear.leftComp k Y f ∘ₗ Linear.rightComp k Z b
    have l : sandwich k (f ≫ g) b = v ∘ₗ u := by
      ext z
      simp [u,v,Linear.leftComp,Linear.rightComp]
    have r : sandwich k (g ≫ f) b = u ∘ₗ v := by
      ext z
      simp [u,v,Linear.leftComp,Linear.rightComp]
    change LinearMap.trace k _ (sandwich k (f ≫ g) b) =
      LinearMap.trace k _ (sandwich k (g ≫ f) b)
    rw [l,r,LinearMap.trace_comp_comm']

def targetTrace (a : X ⟶ X) : CyclicTrace k C k where
  tr Y := (LinearMap.trace k _).comp
    (show (Y ⟶ Y) →ₗ[k] Module.End k (X ⟶ Y) from
      { toFun := fun b => sandwich k a b
        map_add' := fun b c => LinearMap.ext fun f => by
          simp only [sandwich_apply,Preadditive.comp_add,LinearMap.add_apply]
        map_smul' := fun r b => LinearMap.ext fun f => by
          simp only [sandwich_apply,Linear.comp_smul,LinearMap.smul_apply,RingHom.id_apply] })
  cyclic {Y Z} f g := by
    let u := Linear.rightComp k X f
    let v := Linear.leftComp k Y a ∘ₗ Linear.rightComp k X g
    have l : sandwich k a (f ≫ g) = v ∘ₗ u := by
      ext z
      simp [u,v,Linear.leftComp,Linear.rightComp]
    have r : sandwich k a (g ≫ f) = u ∘ₗ v := by
      ext z
      simp [u,v,Linear.leftComp,Linear.rightComp]
    change LinearMap.trace k _ (sandwich k a (f ≫ g)) =
      LinearMap.trace k _ (sandwich k a (g ≫ f))
    rw [l,r,LinearMap.trace_comp_comm']

variable [IsAlgClosed k]

/-- The same scalar works for every cyclic trace. -/
theorem scalar (ind : Indecomposable X) (a : X ⟶ X) :
    ∃ r : k, ∀ t : CyclicTrace k C k, t.tr X a = r * t.tr X (𝟙 X) := by
  have : Nontrivial (X ⟶ X) := nontrivial_of_ne _ _ (mt (IsZero.iff_id_eq_zero X).mpr ind.1)
  have : Nontrivial (End X) := (End.homEquiv (X := X)).nontrivial
  have : FiniteDimensional k (End X) := End.linearEquiv.symm.finiteDimensional
  obtain ⟨r,hr⟩ := spectrum.nonempty_of_isAlgClosed_of_finiteDimensional k (End.of a)
  rw [spectrum.mem_iff, IsUnit.sub_iff, isUnit_iff_isIso, Algebra.algebraMap_eq_smul_one,
    End.sub_asHom,End.smul_asHom,End.one_asHom] at hr
  refine ⟨r,fun t => ?_⟩
  have z := t.trace_noniso (LocallyFinite.finite_length (k := k) X) ind (a - r • 𝟙 X) hr
  rwa [map_sub,map_smul,smul_eq_mul,sub_eq_zero] at z

omit [IsAlgClosed k] in
theorem trace_id :
    LinearMap.trace k _ (sandwich k (𝟙 X) (𝟙 Y)) = (Module.finrank k (X ⟶ Y) : k) := by
  have e : sandwich k (𝟙 X) (𝟙 Y) = LinearMap.id := LinearMap.ext fun f => by simp
  rw [e,LinearMap.trace_id]

end CatLib.ProjectiveTrace

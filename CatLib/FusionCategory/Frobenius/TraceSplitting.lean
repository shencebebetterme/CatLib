/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 05:12:38 +08:00
-/
module

public import CatLib.NumberTheory.TraceLattice
public import Mathlib.RingTheory.Artinian.Module

/-! # Detecting complete reducibility by the image trace form

The Jacobson radical of the finite-dimensional image algebra is
nilpotent. Its product with any element has zero operator trace, so
nondegeneracy forces the radical to vanish.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open Module
open scoped Classical MonoidAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {K G V : Type*} [Field K] [Monoid G] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (ρ : Representation K G V)

omit [FiniteDimensional K V] in
theorem semisimple_of_image_semisimple [IsSemisimpleRing ρ.asAlgebraHom.range] :
    ρ.IsSemisimpleRepresentation := by
  let A := ρ.asAlgebraHom.range
  let f : K[G] →+* A := ρ.asAlgebraHom.rangeRestrict.toRingHom
  let : Module A V := Module.compHom V A.val.toRingHom
  have : RingHomSurjective f := ⟨ρ.asAlgebraHom.rangeRestrict_surjective⟩
  let e : ρ.asModule →ₛₗ[f] V :=
    { ρ.asModuleEquiv.toAddEquiv.toAddMonoidHom with map_smul' := fun _ _ => rfl }
  apply ρ.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule.mpr
  exact (e.isSemisimpleModule_iff_of_bijective ρ.asModuleEquiv.bijective).mpr inferInstance

theorem semisimple_of_trace_separates
    (sep : ∀ X ∈ Submodule.span K (Set.range ρ),
      (∀ Y ∈ Submodule.span K (Set.range ρ), LinearMap.trace K V (Y * X) = 0) → X = 0) :
    ρ.IsSemisimpleRepresentation := by
  rw [← image_eq_span_range ρ] at sep
  let A := ρ.asAlgebraHom.range
  let : IsArtinianRing A := isArtinian_of_tower K (inferInstance : IsArtinian K A)
  have : IsSemisimpleRing A := by
    apply IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr
    apply bot_unique
    intro X hX
    apply (Submodule.mem_bot A).mpr
    apply Subtype.ext
    apply sep X.val X.property
    intro Y hY
    let Z : A := (⟨Y,hY⟩ : A) * X
    have hz : Z ∈ Ring.jacobson A := (Ring.jacobson A).mul_mem_left _ hX
    obtain ⟨n,hn⟩ := IsSemiprimaryRing.isNilpotent (R := A)
    have mem := Ideal.pow_mem_pow hz n
    rw [hn] at mem
    have eq : Z^n = 0 := (Submodule.mem_bot A).mp mem
    have nil : IsNilpotent (Y * X.val) := ⟨n,by
      change Z.val ^ n = 0
      rw [← Subalgebra.coe_pow,eq,Subalgebra.coe_zero]⟩
    exact (LinearMap.isNilpotent_trace_of_isNilpotent nil).eq_zero
  exact semisimple_of_image_semisimple ρ

theorem semisimple_iff_trace_separates [CharZero K] :
    ρ.IsSemisimpleRepresentation ↔ ∀ X ∈ Submodule.span K (Set.range ρ),
      (∀ Y ∈ Submodule.span K (Set.range ρ), LinearMap.trace K V (Y * X) = 0) → X = 0 :=
  ⟨fun _ _ => trace_separates_image ρ,semisimple_of_trace_separates ρ⟩

end CatLib.Frobenius

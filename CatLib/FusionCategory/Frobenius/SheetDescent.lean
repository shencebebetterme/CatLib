/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 20:48:04 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SheetTransport
public import CatLib.FusionCategory.Frobenius.FiniteSemisimple
public import CatLib.FusionCategory.Frobenius.NormalRestriction
public import CatLib.FusionCategory.Frobenius.TraceSplitting

/-! # Semisimplicity of a system carried by a sheet of a finite cover. -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Pencil
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F G : Type} [Group F] [TopologicalSpace F] [Group G] [TopologicalSpace G]
    {x : F}


open External.Companion External.Companion.Weights Module
namespace Chart
variable {V : Type} [AddCommGroup V] [Module ℂ V]
  {ℓ p : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
  (D : Chart x G)


open Representation

theorem on_sheet {R : Representation ℂ F V} [FiniteDimensional ℂ V]
    (h : R.IsSemisimpleRepresentation) :
    IsSemisimpleRepresentation (R.comp D.sheet.subtype) := by
  let a := MulAction.toPermHom F D.Sheets
  have sub : a.ker ≤ D.sheet := by
    intro g hg
    have e : (↑g : D.Sheets) = D.base := by
      have m : g • D.base = D.base := DFunLike.congr_fun (show a g = 1 from hg) D.base
      rwa [base,D.smul_class,mul_one] at m
    have b := QuotientGroup.eq.mp e.symm
    rwa [inv_one,one_mul] at b
  let i := Subgroup.inclusion sub
  have cover : (a.comp D.sheet.subtype).ker ≤ i.range :=
    fun g hg => ⟨⟨g.val,hg⟩,rfl⟩
  exact Boundary.finite_semisimple _ _ cover (Boundary.normal_restriction _ a.ker h)

omit [TopologicalSpace F] in
theorem quotient {W : Type} [AddCommGroup W] [Module ℂ W]
    {R : Representation ℂ F W} {S : Representation ℂ F V}
    (h : R.IsSemisimpleRepresentation) (p : W →ₗ[ℂ] V) (s : Surjective p)
    (e : ∀ g w, p (R g w) = S g (p w)) :
    S.IsSemisimpleRepresentation := by
  let f := IntertwiningMap.equivLinearMapAsModule R S
    (p.intertwiningMap_of_isIntertwiningMap R S e)
  have := (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule R).mp h
  apply (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule S).mpr
  apply IsSemisimpleModule.of_surjective f
  intro v
  obtain ⟨w,hw⟩ := s (S.asModuleEquiv v)
  exact ⟨R.asModuleEquiv.symm w,S.asModuleEquiv.injective hw⟩

theorem descends {ρ : Representation ℂ G V} [FiniteDimensional ℂ V]
    (ss : (D.action ρ).IsSemisimpleRepresentation) :
    ρ.IsSemisimpleRepresentation := by
  let R : Representation ℂ D.sheet V := ρ.comp D.map.toMonoidHom
  have sub : R.IsSemisimpleRepresentation :=
    quotient (D.on_sheet ss) (LinearMap.proj D.base) (fun w => ⟨fun _ => w,rfl⟩)
      (fun g v => D.at_base ρ g v)
  have eq : range R = range ρ := by
    ext X
    exact ⟨by rintro ⟨h,rfl⟩; exact ⟨D.map h,rfl⟩,by
      rintro ⟨g,rfl⟩
      obtain ⟨t,rfl⟩ := D.onto g
      exact ⟨t,rfl⟩⟩
  rwa [semisimple_iff_trace_separates,eq,← semisimple_iff_trace_separates] at sub

end Chart

end CatLib.Frobenius.Pencil

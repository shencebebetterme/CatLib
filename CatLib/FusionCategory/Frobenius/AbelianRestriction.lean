/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 03:41:04 +08:00
-/
module
public import CatLib.FusionCategory.Frobenius.AbelianMonodromy
public import CatLib.FusionCategory.Frobenius.FiniteSemisimple
public import CatLib.FusionCategory.Frobenius.PentagonSpecialization

/-! # All restrictions of semisimple virtually abelian systems split
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth.Torus
open Module Filter Topology Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 670000

open External.Companion External.Companion.Weights
variable {ℓ : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
    {G F I V : Type} [Group G] [Group F] [AddCommGroup V] [Module ℂ V]
    {b : Basis I ℂ V} {τ : Representation ℂ G V}


theorem Diagonal.virtual [TopologicalSpace G] [TopologicalSpace F] [Finite F]
    {q : G →ₜ* F} (d : Diagonal κ q τ b) : VirtuallyAbelian τ := by
  refine ⟨q.toMonoidHom.ker,inferInstance,fun g hg a ha => b.ext fun i => ?_⟩
  rw [End.mul_apply,End.mul_apply,d.eigen g hg,d.eigen a ha,map_smul,map_smul,
    d.eigen g hg,d.eigen a ha,smul_comm]

variable [FiniteDimensional ℂ V]

theorem abelian_ss (s : τ.IsSemisimpleRepresentation)
    (c : ∀ g h, Commute (τ g) (τ h)) (a : F →* G) :
    Representation.IsSemisimpleRepresentation (τ.comp a) := by
  let H := τ.toHomUnits.range
  let p : G →* H := τ.toHomUnits.rangeRestrict
  let A : Representation ℂ H V := (Units.coeHom _).comp H.subtype
  have onto : Surjective p := τ.toHomUnits.rangeRestrict_surjective
  have t : A.IsSemisimpleRepresentation :=
    (RepresentationTheory.semisimple_iff_of_span_eq τ A
      (congrArg (Submodule.span ℂ) (onto.range_comp A))).mp s
  apply Boundary.factor_semisimple t (p.comp a)
  intro u
  obtain ⟨g,rfl⟩ := onto u
  exact ⟨1,p g,by rw [map_one,one_mul],fun k => Subtype.ext (Units.ext (c g (a k)).eq)⟩

theorem VirtuallyAbelian.restriction (h : VirtuallyAbelian τ) (s : τ.IsSemisimpleRepresentation)
    (a : F →* G) : Representation.IsSemisimpleRepresentation (τ.comp a) := by
  obtain ⟨H,f,c⟩ := h
  let q := (QuotientGroup.mk' H.normalCore).comp a
  let i : q.ker →* H.normalCore :=
    (a.comp q.ker.subtype).codRestrict _ (fun x => (QuotientGroup.eq_one_iff _).mp x.property)
  apply Boundary.finite_semisimple q q.ker.subtype (by rw [Subgroup.range_subtype])
  exact abelian_ss (Boundary.normal_restriction τ H.normalCore s)
    (fun g b => c g (H.normalCore_le g.property) b (H.normalCore_le b.property)) i


omit [FiniteDimensional ℂ V] in
theorem VirtuallyAbelian.bundled [Finite I] {A : I → Representation ℂ G V}
    (h : ∀ i, VirtuallyAbelian (A i)) : VirtuallyAbelian (Hodge.Weighted.bundle A) := by
  choose H t e using h
  refine ⟨⨅ i, H i,Subgroup.finiteIndex_iInf t,fun g hg k hk =>
    LinearMap.ext fun v => funext fun i => ?_⟩
  exact DFunLike.congr_fun
    (e i g (Subgroup.mem_iInf.mp hg i) k (Subgroup.mem_iInf.mp hk i)).eq (v i)

omit [FiniteDimensional ℂ V] in
theorem VirtuallyAbelian.trivial (G V : Type) [Group G] [AddCommGroup V] [Module ℂ V] :
    VirtuallyAbelian (Representation.trivial ℂ G V) :=
  ⟨⊤,inferInstance,fun _ _ _ _ => Commute.refl 1⟩
end CatLib.Frobenius.Growth.Torus

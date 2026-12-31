/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 13:11:23 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CoverTransport
public import CatLib.Topology.Covering.Transport

/-! # Connected regular covers with prescribed monodromy -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Travel

open Topology MulOpposite PathGeometry
open scoped unitInterval
open Path.Homotopic.Quotient renaming mk → pathClass

variable {X Y Z G H D : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [Group G] [Group H] [Group D] {x : X}

variable [MulAction G Y] {q : Y → X} (C : IsQuotientCoveringMap q G) (y : q ⁻¹' {x})

theorem connected [PathConnectedSpace X] (onto : Surjective (Transport.loops C y)) :
    PathConnectedSpace Y := by
  have step (g : G) : Joined y.val (g • y.val) := by
    obtain ⟨a,rfl⟩ := onto g
    obtain ⟨a,rfl⟩ := op_surjective a
    obtain ⟨p,rfl⟩ := FundamentalGroup.exists_loop a
    obtain ⟨l,_,u,v⟩ := Transport.follow C y p
    exact ⟨⟨l,u,v⟩⟩
  have reach (z : Y) : Joined y.val z := by
    let p := PathConnectedSpace.somePath (q z) x
    obtain ⟨l,e,r⟩ := C.isCoveringMap.exists_path_lifts p.toContinuousMap z p.source
    obtain ⟨g,t⟩ := C.apply_eq_iff_mem_orbit.mp
      (show q (l 1) = q y.val from (congrFun e 1).trans (p.target.trans (Eq.symm y.2)))
    exact (step g).trans (Joined.symm ⟨⟨l,r,t.symm⟩⟩)
  exact ⟨⟨y⟩,fun u v => (reach u).symm.trans (reach v)⟩

def opposite (a : (FundamentalGroup X x)ᵐᵒᵖ →* G) : FundamentalGroup X x →* Gᵐᵒᵖ where
  toFun u := op (a (op u))
  map_mul' u v := by simp
  map_one' := by simp

theorem realize [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    (l : SemilocallySimplyConnected X)
    (a : (FundamentalGroup X x)ᵐᵒᵖ →* G) (s : Surjective a) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : MulAction G Y) (q : Y → X)
      (C : IsQuotientCoveringMap q G) (y : q ⁻¹' {x}),
      PathConnectedSpace Y ∧ Transport.loops C y = a := by
  obtain ⟨Y,_,_,q,C,y,h⟩ :=
    exists_isQuotientCoveringMap_fundamentalGroupToMulOpposite_eq (opposite a) l
  have eq : Transport.loops C y = a := by
    ext u
    rw [Transport.loops,MonoidHom.coe_mk,OneHom.coe_mk,h]
    rfl
  exact ⟨Y,_,_,q,C,y,connected C y (by rwa [eq]),eq⟩

theorem loops_kernel {a : FundamentalGroup X x} (e : Transport.loops C y (op a) = 1) :
    a ∈ (FundamentalGroup.mapOfEq (⟨q,C.continuous⟩ : C(Y,X)) (show q y.val = x from y.2)).range := by
  obtain ⟨p,rfl⟩ := FundamentalGroup.exists_loop a
  obtain ⟨l,t,u,v⟩ := Transport.follow C y p
  rw [e,one_smul] at v
  let d : Path y.val y.val := ⟨l,u,v⟩
  refine ⟨FundamentalGroup.fromPath (pathClass d),CategoryTheory.End.ext ?_⟩
  rw [FundamentalGroup.mapOfEq_apply]
  exact congrArg pathClass (Path.ext t)

variable [MulAction H Z] {r : Z → X} (B : IsQuotientCoveringMap r H) (z : r ⁻¹' {x})

theorem continuous_lift [PathConnectedSpace Y] [LocallyPathConnectedSpace X]
    (h : (Transport.loops C y).ker ≤ (Transport.loops B z).ker) :
    ∃ F : C(Y,Z), F y.val = z.val ∧ r ∘ F = q := by
  obtain ⟨y,_⟩ := y
  have t : q y = x := by assumption
  subst x
  have := locally_of_cover C.isCoveringMap
  apply ExistsUnique.exists
  apply B.isCoveringMap.existsUnique_continuousMap_lifts_of_range_le
    (f := ⟨q,C.continuous⟩) (show r z.val = q y from z.2)
  rintro _ ⟨a,rfl⟩
  apply loops_kernel B z
  apply h
  obtain ⟨p,rfl⟩ := FundamentalGroup.exists_loop a
  change Transport.loops C ⟨y,rfl⟩ (op (FundamentalGroup.fromPath (pathClass
    (p.map C.continuous)))) = 1
  apply C.isCancelSMul.right_cancel _ _ y
  rw [one_smul]
  exact (Transport.compute C ⟨y,rfl⟩ _ p.toContinuousMap rfl p.source).trans p.target

theorem lift_action [PathConnectedSpace Y] [LocallyPathConnectedSpace X]
    (a : G →* H) (h : a.comp (Transport.loops C y) = Transport.loops B z) :
    ∃ F : C(Y,Z), F y.val = z.val ∧ r ∘ F = q ∧
      ∀ (g : G) (u : Y), F (g • u) = a g • F u := by
  obtain ⟨F,w,b⟩ := continuous_lift C y B z fun t ht => by
    rw [← h,MonoidHom.mem_ker,MonoidHom.comp_apply,show Transport.loops C y t = 1 from ht,map_one]
  refine ⟨F,w,b,fun g => ?_⟩
  have m : F (g • y.val) = a g • F y.val := by
    obtain ⟨u,rfl⟩ := Transport.onto C y g
    obtain ⟨u,rfl⟩ := op_surjective u
    obtain ⟨p,rfl⟩ := FundamentalGroup.exists_loop u
    obtain ⟨l,t,u,v⟩ := Transport.follow C y p
    rw [← v,← MonoidHom.comp_apply,h,w]
    exact (Transport.compute B z p (F.comp l)
      (by change r ∘ F ∘ l = _; rw [← comp_assoc,b]; exact t)
      ((congrArg F u).trans w)).symm
  have cf : Continuous (fun u => F (g • u)) := F.continuous.comp (C.continuous_const_smul g)
  have cg : Continuous (fun u => a g • F u) := (B.continuous_const_smul _).comp F.continuous
  exact congrFun (B.isCoveringMap.eq_of_comp_eq cf cg (funext fun u => by
    change r (F (g • u)) = r (a g • F u)
    rw [B.map_smul,← comp_apply (f := r) (g := ⇑F),b,C.map_smul]
    exact (congrFun b u).symm) y.val m)

end Travel

end CatLib.Frobenius.External.Companion.Specialization

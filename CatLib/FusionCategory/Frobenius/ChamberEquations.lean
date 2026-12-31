/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 00:21:23 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ProjectedPotentials
public import CatLib.FusionCategory.Frobenius.WeightEquations

/-! # Linear compactness for the standard chambers in all lengths and ranks -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion External.Companion.Weights Module Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


namespace Association
open Sphere Hodge External Hodge.Weighted groupCohomology Boundary
variable {n r : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    {μ : Hodge.Weighted.Weights (Ordered r 4)}

namespace Chamber
abbrev Target (V : Type) := Side → V × V × V

variable (τ : Representation ℂ (Ordered r n) V) (p : Packets n)
    (b : cocycles₁ (Rep.of τ))

/-- A potential at each vertex gives two primitives and a period on
each directed side. -/
def sides : (Flag → V) →ₗ[ℂ] Target V where
  toFun u e :=
    (diff τ (u (Weighted.first e)) (p.loopAt r e.val.2.1),
     diff τ (u (last e)) (p.loopAt r e.val.2.2),u (Weighted.first e) - u (last e))
  map_add' u v := by
    funext e
    simp only [diff,Pi.add_apply,map_add,Prod.mk_add_mk,add_sub_add_comm]
  map_smul' a u := by
    funext e
    simp only [diff,Pi.smul_apply,map_smul,RingHom.id_apply,Prod.smul_mk,← smul_sub]

def column (g : Ordered r 4) : Target V :=
  fun e => (0,0,b (p.edge r e.property g) - b (p.edge r e.property (Four.turnPair r g)))

def rhs : Target V :=
  fun e => (-b (p.loopAt r e.val.2.1),-b (p.loopAt r e.val.2.2),0)

variable [FiniteDimensional ℂ V]

theorem range_iff (h : Hodge.Weighted.System μ V) (s : EdgeSemisimple τ p) :
    lift μ (column τ p b) - rhs τ p b ∈ (sides τ p).range ↔
      ∃ u, Primitives h.forms τ p s b u := by
  have eq (e : Side) :
      (lift μ (column τ p b) - rhs τ p b) e =
        (b (p.loopAt r e.val.2.1),b (p.loopAt r e.val.2.2),
          (h.forms.form _ (s e.property)).value (restrict b (p.edge r e.property))) := by
    unfold column rhs
    rw [Sample.lift_pi,Pi.sub_apply,Sample.lift_prod,Sample.lift_prod,lift_sub,
      Hodge.Weighted.period]
    simp only [show (fun _ : Ordered r 4 => (0 : V)) = 0 from rfl,map_zero,
      Prod.mk_sub_mk,zero_sub,neg_neg,sub_zero]
    rfl
  rw [LinearMap.mem_range]
  apply exists_congr
  intro u
  constructor
  · intro t x y z e
    have m := (congrFun t ⟨(x,y,z),e⟩).trans (eq _)
    exact Prod.mk.inj m |>.imp_right Prod.mk.inj
  intro t
  funext e
  rw [eq]
  obtain ⟨x,y,z⟩ := t e.property
  exact Prod.ext x (Prod.ext y z)

end Chamber

variable [FiniteDimensional ℂ V] {τ : Representation ℂ (Ordered r n) V}

/-- The four-point functional works at every packet on this system. -/
structure Chambers (μ : Hodge.Weighted.Weights (Ordered r 4))
    (τ : Representation ℂ (Ordered r n) V) : Prop where
  system : Hodge.Weighted.System μ V
  solve : ∀ p : Packets n, Hodge.Compatible system.forms τ p

theorem chambers_of_equations (h : Coordinates.Consequences (fun ν => Chambers ν τ) μ) :
    Chambers μ τ := by
  have m : Hodge.Weighted.System μ V := (h.mono (Q := fun ν => Hodge.Weighted.System ν V)
    (fun _ q => q.system)).system
  refine ⟨m,fun p => ?_⟩
  obtain ⟨_,w⟩ := h.witness
  obtain ⟨s,_⟩ := (Hodge.compatible_iff _ _ _).mp (w.solve p)
  refine (Hodge.compatible_iff _ _ _).mpr ⟨s,fun b => (Chamber.range_iff τ p b m s).mp ?_⟩
  apply h.member
  intro ν a
  obtain ⟨s',t⟩ := (Hodge.compatible_iff _ _ _).mp (a.solve p)
  exact (Chamber.range_iff τ p b a.system s').mpr (t b)

end Association

end CatLib.Frobenius.Growth

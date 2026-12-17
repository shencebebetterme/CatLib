/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 08:49:35 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.AffineTransfer

/-! # Transport of the five-point primitive equations to a packet subgroup -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Hodge.Packets
open Sphere External Boundary Constituent groupCohomology Module
open scoped Classical
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 220000

variable {n r : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (p : Packets n) (S : FourForms V r) (ρ : Representation ℂ (Ordered r n) V)
    (ss : EdgeSemisimple ρ p)

local notation "R" => MonoidHom.comp ρ (Subgroup.subtype (group p r))
local notation "B" => Rep.of R

def ChartSolution (b : cocycles₁ (Rep.of (ρ.comp (p.group r).subtype))) (u : Flag → V) : Prop :=
  ∀ {s x y} (e : Edge s x y),
    ρ (p.loopAt r x) (u {s,x}) - u {s,x} = b (p.step r x) ∧
    ρ (p.loopAt r y) (u {s,y}) - u {s,y} = b (p.step r y) ∧
    u {s,x} - u {s,y} = (S.form _ (ss e)).value (restrict b (p.curve r e))

theorem chart_common (b : cocycles₁ B) (v : V) (hv : ∀ g, R g v - v = b g) :
    p.ChartSolution S ρ ss b (fun _ => v) := by
  intro s x y e
  have vanish := (S.form _ (ss e)).exact_zero (restrict b (p.curve r e))
    ((H1π_eq_zero_iff _).mpr ⟨v,funext fun g => hv (p.curve r e g)⟩) false true 1
  have fixed (d) (hd : diagonal d) : ρ (p.loopAt r d) v - v = b (p.step r d) := by
    rw [← p.step_val r d hd]
    exact hv _
  exact ⟨fixed x e.start,fixed y e.finish,(sub_self v).trans vanish.symm⟩

theorem chart_push (σ : Representation ℂ (Ordered r 5) V) (t : EdgeSemisimple σ Five.chart)
    (c : cocycles₁ (Rep.of σ)) (u : Flag → V) (hu : Primitives S σ Five.chart t c u)
    (b : cocycles₁ B) (L : End ℂ V)
    (loop : ∀ d : Diagonal, diagonal d →
      (∀ v, L (σ (Five.chart.loopAt r d) v) = ρ (p.loopAt r d) (L v)) ∧
      L (c (Five.chart.loopAt r d)) = b (p.step r d))
    (edge : ∀ {s x y} (e : Edge s x y) (g : Ordered r 4),
      (∀ v, L (σ (Five.chart.edge r e g) v) = ρ (p.edge r e g) (L v)) ∧
      L (c (Five.chart.edge r e g)) = b (p.curve r e g)) :
    p.ChartSolution S ρ ss b (fun i => L (u i)) := by
  intro s x y e
  obtain ⟨a,d,f⟩ := hu e
  refine ⟨?_,?_,?_⟩
  · rw [← (loop x e.start).1,← map_sub,a,(loop x e.start).2]
  · rw [← (loop y e.finish).1,← map_sub,d,(loop y e.finish).2]
  rw [← map_sub,f]
  refine S.flat _ _ (t e) (ss e) L (fun g => (edge e g).1)
    (restrict c (Five.chart.edge r e)) (restrict b (p.curve r e)) ⟨0,?_⟩ false true 1
  intro g
  rw [map_zero,sub_zero]
  exact sub_eq_zero.mpr (edge e g).2

theorem chart_atom [FiniteDimensional ℂ V] (hr : 0 < r)
    (five : FiveCompatible S) (semi : Representation.IsSemisimpleRepresentation R)
    (U : Subrepresentation R) (atom : IsAtom U) (b : cocycles₁ B) (mem : ∀ g, b g ∈ U) :
    ∃ u, p.ChartSolution S ρ ss b u := by
  let C := Rep.of U.toRepresentation
  let : FiniteDimensional ℂ C := inferInstanceAs (FiniteDimensional ℂ U.toSubmodule)
  have irr : C.ρ.IsIrreducible := irreducible_of_atom atom
  let d : cocycles₁ C := ⟨fun g => ⟨b g,mem g⟩,(mem_cocycles₁_iff _).mpr fun g h =>
    Subtype.ext ((mem_cocycles₁_iff b).mp b.2 g h)⟩
  by_cases van : H1π C d = 0
  · obtain ⟨v,hv⟩ := (H1π_eq_zero_iff d).mp van
    exact ⟨fun _ => v.val,p.chart_common S ρ ss b v.val (fun g => congrArg Subtype.val (congrFun hv g))⟩
  obtain ⟨q,sur,loops,edges⟩ := p.contract_cocycle hr C irr d van
  obtain ⟨P,ret,_⟩ := split semi U
  obtain ⟨σ,t,c,rel⟩ := AffineImage.transfer d irr q sur U.toSubmodule.subtype P ret
  obtain ⟨h,solve⟩ := (compatible_iff S σ Five.chart).mp (five σ t)
  obtain ⟨u,hu⟩ := solve c
  refine ⟨fun j => (P (u j)).val,p.chart_push S ρ ss σ h c u hu b (U.toSubmodule.subtype.comp P) ?_ ?_⟩
  · intro x hx
    obtain ⟨a,f⟩ := rel _ _ (loops x hx)
    rw [← p.step_val r x hx]
    exact ⟨fun v => congrArg Subtype.val (a v),congrArg Subtype.val f⟩
  intro s x y e g
  obtain ⟨a,f⟩ := rel _ _ (edges e g)
  exact ⟨fun v => congrArg Subtype.val (a v),congrArg Subtype.val f⟩

end CatLib.Frobenius.Hodge.Packets

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 21:22:21 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.EndpointPaths
public import CatLib.FusionCategory.Frobenius.LocalRestriction

/-! # Constructing chamber forms from simultaneous primitive equations

The unknowns for a single cocycle are vectors at the flags. They need
not be chosen linearly or compatibly with addition of a coboundary.
Splitting the space of solutions over first cohomology provides both
properties, and the endpoint comparison recovers the framed pullbacks.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Hodge
open Sphere Boundary groupCohomology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {n r : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (S : FourForms V r) (ρ : Representation ℂ (Ordered r n) V) (p : Packets n)

def EdgeSemisimple : Prop :=
  ∀ {s x y : Diagonal} (e : Edge s x y),
    Representation.IsSemisimpleRepresentation (ρ.comp (p.edge r e))

variable (ss : EdgeSemisimple ρ p)
local notation "B" => Rep.of ρ

def Primitives (b : cocycles₁ (Rep.of ρ)) (u : Flag → V) : Prop :=
  ∀ {s x y} (e : Edge s x y),
    ρ (p.loopAt r x) (u {s,x}) - u {s,x} = b (p.loopAt r x) ∧
    ρ (p.loopAt r y) (u {s,y}) - u {s,y} = b (p.loopAt r y) ∧
    u {s,x} - u {s,y} = (S.form _ (ss e)).value (restrict b (p.edge r e))

private def solutions : Submodule ℂ (cocycles₁ (Rep.of ρ) × (Flag → V)) where
  carrier := {z | Primitives S ρ p ss z.1 z.2}
  zero_mem' := by
    intro s x y e
    have z : restrict (0 : cocycles₁ B) (p.edge r e) = 0 := rfl
    simp only [Prod.fst_zero,Prod.snd_zero,Pi.zero_apply,z,map_zero,sub_zero]
    exact ⟨rfl,rfl,trivial⟩
  add_mem' := by
    rintro ⟨b,u⟩ ⟨c,v⟩ hb hc s x y e
    obtain ⟨a,d,f⟩ := hb e
    obtain ⟨a',d',f'⟩ := hc e
    have add : restrict (b+c) (p.edge r e) = restrict b (p.edge r e) + restrict c (p.edge r e) := rfl
    simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,add,map_add,add_sub_add_comm,a,d,f,a',d',f']
    exact ⟨rfl,rfl,trivial⟩
  smul_mem' := by
    rintro t ⟨b,u⟩ hb s x y e
    obtain ⟨a,d,f⟩ := hb e
    have sm : restrict (t • b) (p.edge r e) = t • restrict b (p.edge r e) := rfl
    simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,sm,map_smul,← smul_sub,a,d,f]
    exact ⟨rfl,rfl,trivial⟩

private def data (i j : Flag) (g : Ordered r n) : solutions S ρ p ss →ₗ[ℂ] V where
  toFun z := z.val.1 g - ρ g (z.val.2 j) + z.val.2 i
  map_add' z w := by
    change z.val.1 g + w.val.1 g - ρ g (z.val.2 j + w.val.2 j) + (z.val.2 i + w.val.2 i) = _
    rw [map_add]; abel
  map_smul' t z := by
    change t • z.val.1 g - ρ g (t • z.val.2 j) + t • z.val.2 i = t • _
    rw [map_smul,smul_add,smul_sub]

def Compatible : Prop :=
  ∃ ω : Integral (Rep.of ρ) Flag, ∀ {s x y} (e : Edge s x y), OnEdge S ρ p ω e

theorem compatible_of_primitives
    (solve : ∀ b : cocycles₁ (Rep.of ρ), ∃ u, Primitives S ρ p ss b u) :
    Compatible S ρ p := by
  let D := solutions S ρ p ss
  let π := (H1π B).hom
  let q : D →ₗ[ℂ] H1 B := π.comp ((LinearMap.fst ℂ _ _).comp D.subtype)
  have onto : Function.Surjective q := by
    intro x
    obtain ⟨b,rfl⟩ := External.H1π_onto B x
    obtain ⟨u,h⟩ := solve b
    exact ⟨⟨(b,u),h⟩,rfl⟩
  obtain ⟨t,ht⟩ := q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  let z := t.comp π
  have lift (b : cocycles₁ B) : π (z b).val.1 = π b := LinearMap.congr_fun ht (π b)
  let ω : Integral B Flag := {
    path i j g := (data S ρ p ss i j g).comp z
    compose := by
      intro i j k g h b
      let c := (z b).val.1
      let u := (z b).val.2
      change c (g*h) - ρ (g*h) (u k) + u i =
        ρ g (c h - ρ h (u k) + u j) + (c g - ρ g (u j) + u i)
      rw [(mem_cocycles₁_iff c).mp c.2,map_mul,Module.End.mul_apply,map_add,map_sub]
      abel
    represents := by
      intro i b
      have vanish : π (b - (z b).val.1) = 0 := by rw [map_sub,lift,sub_self]
      obtain ⟨v,hv⟩ := (H1π_eq_zero_iff _).mp vanish
      let u := (z b).val.2
      refine ⟨v + u i,fun g => ?_⟩
      have eq : ρ g v - v = b g - (z b).val.1 g := congrFun hv g
      change (z b).val.1 g - ρ g (u i) + u i = b g - (ρ g (v + u i) - (v + u i))
      rw [map_add,add_sub_add_comm,eq]
      abel
    exact_zero := by
      intro b hb i j g
      change π b = 0 at hb
      rw [LinearMap.comp_apply,show z b = 0 by change t (π b) = 0; rw [hb,map_zero],map_zero] }
  refine ⟨ω,?_⟩
  intro s x y e
  refine onEdge_iff.mpr ⟨ss e,fun b => ?_⟩
  let c := (z b).val.1
  let u := (z b).val.2
  have sol : Primitives S ρ p ss c u := (z b).property
  obtain ⟨a,d,f⟩ := sol e
  have eq : (S.form _ (ss e)).value (restrict c (p.edge r e)) =
      (S.form _ (ss e)).value (restrict b (p.edge r e)) := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    have van : π (c-b) = 0 := by rw [map_sub,show π c = π b from lift b,sub_self]
    exact (S.form _ (ss e)).exact_zero (restrict (c-b) (p.edge r e))
      (by
        change H1π (pull B (p.edge r e)) (restrict (c-b) (p.edge r e)) = 0
        rw [← External.restrictH1_apply,show H1π B (c-b) = 0 from van,map_zero]) false true 1
  refine ⟨?_,?_,?_⟩
  · change c _ - ρ _ (u {s,x}) + u {s,x} = 0
    rw [← a]; abel
  · change c _ - ρ _ (u {s,y}) + u {s,y} = 0
    rw [← d]; abel
  · change c 1 - ρ 1 (u {s,y}) + u {s,x} = _
    rw [cocycles₁_map_one c,map_one ρ,Module.End.one_apply,← eq,← f]
    abel

theorem compatible_iff : Compatible S ρ p ↔
    ∃ h : EdgeSemisimple ρ p, ∀ b : cocycles₁ (Rep.of ρ), ∃ u, Primitives S ρ p h b u := by
  refine ⟨?_,fun ⟨h,solve⟩ => compatible_of_primitives S ρ p h solve⟩
  rintro ⟨ω,hw⟩
  have h : EdgeSemisimple ρ p := fun e => (onEdge_iff.mp (hw e)).choose
  refine ⟨h,fun b => ?_⟩
  obtain ⟨v,hv⟩ := ω.represents ∅ b
  let u (i : Flag) : V := v - ω.segment ∅ i b
  have prim (i : Flag) (g : Ordered r n) (hg : ω.path i i g b = 0) :
      ρ g (u i) - u i = b g := by
    have eq := ω.loop_relation ∅ i g b
    rw [hg,zero_add,hv] at eq
    change ρ g (v - ω.segment ∅ i b) - (v - ω.segment ∅ i b) = _
    have aux : ρ g (ω.segment ∅ i b) =
        ω.segment ∅ i b - (b g - (ρ g v - v)) := eq_sub_of_add_eq eq
    rw [map_sub,aux]
    abel
  refine ⟨u,?_⟩
  intro s x y e
  obtain ⟨t,ht⟩ := onEdge_iff.mp (hw e)
  obtain ⟨a,d,f⟩ := ht b
  refine ⟨prim _ _ a,prim _ _ d,?_⟩
  refine Eq.trans ?_ f
  rw [ω.potential ∅]
  unfold u
  abel

/-- A common primitive works for every system of four-point forms. -/
theorem primitives_of_common (b : cocycles₁ (Rep.of ρ)) (v : V)
    (hv : ∀ x, diagonal x → ρ (p.loopAt r x) v - v = b (p.loopAt r x)) :
    ∃ u, Primitives S ρ p ss b u := by
  refine ⟨fun _ => v,?_⟩
  intro s x y e
  refine ⟨hv _ e.start,hv _ e.finish,?_⟩
  have van : TrivialAlong b (p.edge r e) := by
    have le : ⊤ ≤ (TwistQuotient.fixesNegative b v).comap (p.edge r e) := by
      rw [← Four.generate,Subgroup.closure_le]
      rintro _ (rfl|rfl|h)
      · change p.edge r e (Four.zero r) ∈ TwistQuotient.fixesNegative b v
        rw [(p.endpoints r e).1]
        exact hv _ e.start
      · change p.edge r e (Four.one r) ∈ TwistQuotient.fixesNegative b v
        rw [(p.endpoints r e).2]
        exact hv _ e.finish
      exact h.elim
    exact ⟨v,fun g => le (Subgroup.mem_top g)⟩
  exact (sub_self v).trans ((S.form _ (ss e)).exact_zero (restrict b (p.edge r e)) ((trivialAlong_iff b (p.edge r e)).mp van)
    false true 1).symm

end CatLib.Frobenius.Hodge

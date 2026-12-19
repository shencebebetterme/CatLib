/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 11:02:11 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CubicalPeriods
public import CatLib.FusionCategory.Frobenius.LocalRestriction

/-! # Degree-one comparison without a contractible universal cover -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.PathGeometry
open CategoryTheory
open scoped Classical unitInterval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {x y z w : X}

open Path.Homotopic
variable {G : Type} [Group G]
local notation "Q" => Path.Homotopic.Quotient

open groupCohomology Boundary
variable (T : Transport X G) (A : Rep.{0} ℂ G)

open External

variable (o : X)
def loopCocycles : cycles T A →ₗ[ℂ] cocycles₁ (pull A (T.loops o)) where
  toFun c := by
    let v : FundamentalGroup X o → A := fun g => period (T := T) (A := A) c g.toPath
    refine ⟨v,(mem_cocycles₁_iff _).mpr ?_⟩
    intro g h
    exact period_trans (T := T) (A := A) c h.toPath g.toPath
  map_add' a b := by
    ext g
    change period (a+b) g.toPath = period a g.toPath + period b g.toPath
    induction g.toPath with | mk p => rfl
  map_smul' r a := by
    ext g
    change period (r • a) g.toPath = r • period a g.toPath
    induction g.toPath with | mk p => rfl

/-- A group cocycle gives a closed cochain on every space carrying the transport. -/
def fromGroup : cocycles₁ A →ₗ[ℂ] cycles T A where
  toFun b := ⟨fun _ _ p => b (T.along p),by
    refine ⟨fun x => by simp,?_⟩
    intro x y z w p q u v h
    have e := T.along_homotopic h.homotopic
    rw [Transport.along_trans,Transport.along_trans] at e
    simp only [← (mem_cocycles₁_iff b).mp b.property,e]⟩
  map_add' a b := rfl
  map_smul' r a := rfl

theorem loop_fromGroup (b : cocycles₁ A) :
    loopCocycles T A o (fromGroup T A b) = restrict b (T.loops o) := by
  ext g
  change period (fromGroup T A b) g.toPath = b (T.label g.toPath)
  induction g.toPath with | mk p => rfl

variable [PathConnectedSpace X]

/-- Triviality on based loops gives a primitive at all points by
propagating its value at one point. -/
theorem loop_zero_iff (c : cycles T A) :
    H1π _ (loopCocycles T A o c) = 0 ↔ c ∈ LinearMap.range (coboundary T A) := by
  rw [H1π_eq_zero_iff]
  constructor
  · rintro ⟨v,hv⟩
    let a : A := v
    let F (x : X) := A.ρ (T.label (Transport.arm o x)) a - period c (Transport.arm o x)
    have all (x : X) (p : Q o x) : A.ρ (T.label p) a - period c p = F x := by
      let t := Transport.arm o x
      let l := p.trans t.symm
      have e : l.trans t = p := by
        simp [l,Path.Homotopic.Quotient.trans_assoc]
      have val : A.ρ (T.label l) a - a = period c l :=
        congrFun hv (FundamentalGroup.fromPath l)
      change _ = A.ρ (T.label t) a - period c t
      rw [← e,T.trans,period_trans,map_mul,Module.End.mul_apply,← val,map_sub]
      abel
    refine ⟨F,Subtype.ext ?_⟩
    funext x y p
    have eq := all y ((Transport.arm o x).trans (Path.Homotopic.Quotient.mk p))
    rw [T.trans,period_trans,map_mul,Module.End.mul_apply] at eq
    change A.ρ (T.label (Path.Homotopic.Quotient.mk p)) (F x) - F y =
      period c (Path.Homotopic.Quotient.mk p)
    rw [← eq,show F x = _ from (all x (Transport.arm o x)).symm,map_sub]
    abel
  rintro ⟨f,rfl⟩
  refine ⟨f o,funext fun g => ?_⟩
  change A.ρ (T.label g.toPath) (f o) - f o = period (coboundary T A f) g.toPath
  induction g.toPath with | mk p => rfl

theorem fromGroup_exact (b : cocycles₁ A) :
    fromGroup T A b ∈ LinearMap.range (coboundary T A) ↔ TrivialAlong b (T.loops o) := by
  rw [← loop_zero_iff T A o,loop_fromGroup,trivialAlong_iff]


open Transport

private theorem whisker (p : Path x y) :
    T.label (arm o y) * T.loops o ((based o).along p) = T.along p * T.label (arm o x) := by
  change T.label (arm o y) *
    T.label (((arm o x).trans (Path.Homotopic.Quotient.mk p)).trans (arm o y).symm) = _
  rw [← T.trans,Path.Homotopic.Quotient.trans_assoc,Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.trans_refl,T.trans]
  rfl

theorem loop_onto : Function.Surjective (loopCocycles T A o) := by
  intro b
  let v : Edges X A := fun _ y p => A.ρ (T.label (arm o y)) (b ((based o).along p))
  have add {x y z : X} (p : Path x y) (q : Path y z) :
      v x z (p.trans q) = A.ρ (T.along q) (v x y p) + v y z q := by
    dsimp only [v]
    rw [along_trans,(mem_cocycles₁_iff b).mp b.property]
    change A.ρ _ (A.ρ (T.loops o ((based o).along q)) _ + _) = _
    rw [map_add,← Module.End.mul_apply,← map_mul,whisker,map_mul,Module.End.mul_apply]
  have closed : Closed T A v := by
    refine ⟨fun x => by simp [v],?_⟩
    intro x y z w p q u t h
    rw [← add,← add]
    dsimp only [v]
    rw [(based o).along_homotopic h.homotopic]
  let c : cycles T A := ⟨v,closed⟩
  refine ⟨c,?_⟩
  ext g
  change period c g.toPath = b (FundamentalGroup.fromPath g.toPath)
  induction g.toPath with | mk p =>
  change A.ρ (T.label (arm o o)) (b ((based o).along p)) = _
  rw [arm_base,T.refl,map_one,Module.End.one_apply,based_loop]

def onLoops : CubicalH1 T A →ₗ[ℂ] H1 (pull A (T.loops o)) :=
  (LinearMap.range (coboundary T A)).liftQ ((H1π _).hom.comp (loopCocycles T A o))
    (fun c hc => (loop_zero_iff T A o c).mpr hc)

/-- In degree one only path connectedness is needed. -/
def comparison : CubicalH1 T A ≃ₗ[ℂ] H1 (pull A (T.loops o)) :=
  LinearEquiv.ofBijective (onLoops T A o) (by
    constructor
    · apply (injective_iff_map_eq_zero _).mpr
      intro a ha
      obtain ⟨c,rfl⟩ := (LinearMap.range (coboundary T A)).mkQ_surjective a
      exact Submodule.Quotient.mk_eq_zero _ |>.mpr ((loop_zero_iff T A o c).mp ha)
    intro a
    obtain ⟨b,rfl⟩ := H1π_onto _ a
    obtain ⟨c,rfl⟩ := loop_onto T A o b
    exact ⟨(LinearMap.range (coboundary T A)).mkQ c,rfl⟩)

end CatLib.Frobenius.PathGeometry

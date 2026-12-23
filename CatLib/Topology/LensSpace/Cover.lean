/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 07:24:37 +08:00
-/
module

public import CatLib.Topology.LensSpace.Loop
public import Mathlib.Topology.Covering.Quotient
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Normed.Module.Convex

/-! # Cyclic coverings of the lens-space models -/

@[expose] public section
noncomputable section
namespace CatLib.LensSpace.Geometry
open Metric Set Topology
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000


variable (n k : ℕ)

instance compactSpace : CompactSpace (Space n) :=
  isCompact_iff_compactSpace.mp (isCompact_range
    (show Continuous (coordinates n) from continuous_subtype_val.comp (continuous_project n)))

instance connectedSpace : ConnectedSpace (Space n) := by
  let : PathConnectedSpace Disk := isPathConnected_iff_pathConnectedSpace.mp <|
    (convex_closedBall (0:ℂ) (1:ℝ)).isPathConnected
    ⟨0,by simp⟩
  exact ((quotient n).surjective.pathConnectedSpace (continuous_project n)).connectedSpace

def descend {Y : Type*} [TopologicalSpace Y] (f : Solid → Y)
    (_ : Continuous f) (_ : ∀ p q, project n p = project n q → f p = f q) (x : Space n) : Y :=
  f ((quotient n).surjective x).choose

theorem descend_project {Y : Type*} [TopologicalSpace Y] (f : Solid → Y)
    (c : Continuous f) (h : ∀ p q, project n p = project n q → f p = f q) (p : Solid) :
    descend n f c h (project n p) = f p := h _ _ ((quotient n).surjective _).choose_spec

theorem continuous_descend {Y : Type*} [TopologicalSpace Y] (f : Solid → Y)
    (c : Continuous f) (h : ∀ p q, project n p = project n q → f p = f q) :
    Continuous (descend n f c h) :=
  (quotient n).continuous_iff.mpr (by rw [show descend n f c h ∘ project n = f from
    funext (descend_project n f c h)]; exact c)

theorem rim_cases (p q : Solid) (eq : project n p = project n q) :
    p = q ∨ ∃ a b : Circle, p.1 = rim a ∧ q.1 = rim b ∧ a^n / p.2 = b^n / q.2 := by
  rcases (fibers n p q).mp eq with e|⟨a,b,_⟩
  · exact Or.inl e
  right
  let x : Circle := ⟨p.1.val,mem_sphere_zero_iff_norm.mpr a⟩
  let y : Circle := ⟨q.1.val,mem_sphere_zero_iff_norm.mpr b⟩
  exact ⟨x,y,rfl,rfl,(rim_eq n x y _ _).mp eq⟩

def powerCover : Space n → Space (n*k) :=
  descend n (fun p => project (n*k) (p.1,p.2^k))
    ((continuous_project _).comp (by fun_prop))
    (fun p q h => by
      rcases rim_cases n p q h with rfl|⟨a,b,e,f,t⟩
      · rfl
      rw [e,f,rim_eq,pow_mul,pow_mul,← div_pow,← div_pow,t])

theorem cover_project (p : Solid) :
    powerCover n k (project n p) = project (n*k) (p.1,p.2^k) := descend_project n _ _ _ _

theorem continuous_cover : Continuous (powerCover n k) := continuous_descend n _ _ _

theorem cover_surjective [NeZero k] : Function.Surjective (powerCover n k) := by
  intro x
  obtain ⟨⟨z,t⟩,rfl⟩ := (quotient (n*k)).surjective x
  let s := Circle.exp (Complex.arg t / k)
  have h : s^k = t := by
    unfold s
    rw [← Circle.exp_natCast_mul,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne k)),Circle.exp_arg]
  exact ⟨project n (z,s),by rw [cover_project]; simp only [h]⟩

def turnPhase (t : Circle) : Space n → Space n :=
  descend n (fun p => project n (p.1,t*p.2)) ((continuous_project _).comp (by fun_prop))
    (fun p q h => by
      rcases rim_cases n p q h with rfl|⟨a,b,e,f,u⟩
      · rfl
      rw [e,f,rim_eq,mul_comm t,mul_comm t,← div_div,← div_div,u])

theorem turnPhase_project (t : Circle) (p : Solid) :
    turnPhase n t (project n p) = project n (p.1,t*p.2) := descend_project n _ _ _ _

def deck : Subgroup Circle := (powMonoidHom k).ker

theorem deck_card [NeZero k] : Nat.card (deck k) = k := by
  let φ : Fin k → deck k := fun i => ⟨arc k 0 i, show arc k 0 i ^ k = 1 by
    simp [arc_power]⟩
  have e : Function.Bijective φ := by
    constructor
    · intro i j eq
      exact arc_injective k 0 (congrArg Subtype.val eq)
    rintro ⟨a,h⟩
    change a^k = 1 at h
    obtain ⟨i,hi⟩ := (arc_range k 0 a).mpr (by simpa using h)
    exact ⟨i,Subtype.ext hi⟩
  rw [← Nat.card_congr (Equiv.ofBijective φ e),Nat.card_fin]

local instance : MulAction (deck k) (Space n) where
  smul s := turnPhase n s.val
  one_smul x := by
    obtain ⟨p,rfl⟩ := (quotient n).surjective x
    change turnPhase n 1 _ = _
    rw [turnPhase_project,one_mul]
  mul_smul s t x := by
    obtain ⟨p,rfl⟩ := (quotient n).surjective x
    change turnPhase n (s.val*t.val) _ = turnPhase n s.val (turnPhase n t.val _)
    rw [turnPhase_project,turnPhase_project,turnPhase_project,mul_assoc]

local instance : ContinuousConstSMul (deck k) (Space n) :=
  ⟨fun s => show Continuous (turnPhase n s.val) from continuous_descend _ _ _ _⟩

local instance : IsCancelSMul (deck k) (Space n) := by
  rw [isCancelSMul_iff_eq_one_of_smul_eq]
  intro s x
  obtain ⟨⟨z,t⟩,rfl⟩ := (quotient n).surjective x
  change turnPhase n s.val _ = _ → _
  rw [turnPhase_project]
  intro h
  apply Subtype.ext
  change s.val = 1
  suffices w : s.val*t = t by exact mul_right_cancel (w.trans (one_mul t).symm)
  rcases rim_cases n _ _ h with e|⟨a,b,ea,eb,v⟩
  · exact congrArg Prod.snd e
  have e : a = b := Circle.ext (congrArg (fun z : Disk => z.val) (ea.symm.trans eb))
  subst b
  exact div_right_inj.mp v

theorem cover_orbit (x y : Space n) :
    powerCover n k x = powerCover n k y ↔ x ∈ MulAction.orbit (deck k) y := by
  obtain ⟨⟨z,t⟩,rfl⟩ := (quotient n).surjective x
  obtain ⟨⟨w,u⟩,rfl⟩ := (quotient n).surjective y
  constructor
  · rw [cover_project,cover_project]
    intro h
    rcases rim_cases (n*k) _ _ h with e|⟨a,b,ea,eb,v⟩
    · have e₁ : z = w := congrArg Prod.fst e
      have e₂ : t^k = u^k := congrArg Prod.snd e
      refine ⟨⟨t/u,show (t/u)^k = 1 by rw [div_pow,e₂,div_self']⟩,?_⟩
      change turnPhase n (t/u) _ = _
      rw [turnPhase_project]
      simp [e₁]
    change z = rim a at ea
    change w = rim b at eb
    change a^(n*k) / t^k = b^(n*k) / u^k at v
    rw [pow_mul,pow_mul,← div_pow,← div_pow] at v
    let s := (b^n/u)/(a^n/t)
    have hs : s^k = 1 := by unfold s; rw [div_pow,v,div_self']
    refine ⟨⟨s,hs⟩,?_⟩
    change turnPhase n s (project n (w,u)) = _
    rw [turnPhase_project]
    change project n (w,s*u) = _
    rw [ea,eb,rim_eq,mul_comm s,← div_div]
    exact div_div_cancel _ _
  rintro ⟨s,eq⟩
  rw [← eq]
  change powerCover _ _ (turnPhase n s.val _) = _
  rw [turnPhase_project,cover_project,cover_project]
  have hs : s.val^k = 1 := s.property
  simp [mul_pow,hs]

theorem quotient_cover [NeZero k] : IsQuotientCoveringMap (powerCover n k) (deck k) := by
  let : Finite (deck k) := Nat.finite_of_card_ne_zero ((deck_card k).symm ▸ NeZero.ne k)
  let : ProperlyDiscontinuousSMul (deck k) (Space n) := ⟨fun _ _ => Set.toFinite _⟩
  exact ((continuous_cover n k).isClosedMap.isQuotientMap (continuous_cover n k)
    (cover_surjective n k)).isQuotientCoveringMap_of_properlyDiscontinuousSMul
      (fun {_ _} => cover_orbit n k _ _)

theorem covering [NeZero k] : IsCoveringMap (powerCover n k) :=
  (quotient_cover n k).isCoveringMap

theorem cover_card [NeZero k] (x : Space (n*k)) :
    Nat.card (powerCover n k ⁻¹' {x}) = k := by
  obtain ⟨y,hy⟩ := cover_surjective n k x
  exact (Nat.card_congr ((quotient_cover n k).fiberEquivGroup ⟨y,hy⟩)).trans (deck_card k)

end CatLib.LensSpace.Geometry

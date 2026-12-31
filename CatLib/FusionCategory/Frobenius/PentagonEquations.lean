/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 17:53:23 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PentagonSamples

/-! # The finite-dimensional system of pentagon equations -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Hodge.Weighted
open groupCohomology Boundary Sphere Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {r : ℕ} {V W : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]


namespace Sample

abbrev Rows (V : Type) := V × V × V × (Side → V) × ℂ

def column (d : Sample r V) (g : Ordered r 4) : Rows V :=
  (d.c g,diff d.σ d.z g,diff d.σ d.z (Four.turnPair r g),
    fun e => d.b (side r e g) - d.b (side r e (Four.turnPair r g)),0)

def rhs (V : Type) [Zero V] : Rows V := (0,0,0,0,-1)

def level (w : Rows V) := w.2.2.2.2

def residual (d : Sample r V) : Submodule ℂ (Rows V) where
  carrier := {w | diff d.σ w.1 (Four.zero r) = level w • d.c (Four.zero r) ∧
    (∀ g, diff d.σ w.2.1 g = level w • diff d.σ d.z g) ∧ w.2.2.1 = w.2.1 ∧
    ∃ u : Flag → V, ∀ e : Side,
      diff d.ρ (u (first e)) (x r e) = level w • d.b (x r e) ∧
      diff d.ρ (u (last e)) (y r e) = level w • d.b (y r e) ∧
      u (first e) - u (last e) = w.2.2.2.1 e}
  zero_mem' := by
    refine ⟨?_,fun _ => ?_,rfl,0,fun _ => ⟨?_,?_,?_⟩⟩ <;> simp [level,diff]
  add_mem' := by
    rintro a b ⟨h,i,j,u,p⟩ ⟨k,l,m,v,q⟩
    have ad {G : Type} [Group G] (σ : Representation ℂ G V) (x y : V) (g : G) :
        diff σ (x+y) g = diff σ x g + diff σ y g := by
      rw [diff,map_add,add_sub_add_comm]; rfl
    have e : level (a+b) = level a + level b := rfl
    refine ⟨?_,fun g => ?_,?_,u+v,fun f => ?_⟩
    · rw [Prod.fst_add,ad,h,k,e,add_smul]
    · rw [Prod.snd_add,Prod.fst_add,ad,i,l,e,add_smul]
    · change a.2.2.1+b.2.2.1 = a.2.1+b.2.1; rw [j,m]
    obtain ⟨x,y,z⟩ := p f
    obtain ⟨x',y',z'⟩ := q f
    simp only [Pi.add_apply,ad,x,y,x',y',e,add_smul,add_sub_add_comm,z,z']
    exact ⟨trivial,trivial,rfl⟩
  smul_mem' := by
    rintro c a ⟨h,i,j,u,p⟩
    have sm {G : Type} [Group G] (σ : Representation ℂ G V) (x : V) (g : G) :
        diff σ (c • x) g = c • diff σ x g := by
      rw [diff,map_smul,← smul_sub]; rfl
    have e : level (c • a) = c * level a := rfl
    refine ⟨?_,fun g => ?_,?_,c • u,fun f => ?_⟩
    · rw [Prod.smul_fst,sm,h,e,mul_smul]
    · rw [Prod.smul_snd,Prod.smul_fst,sm,i,e,mul_smul]
    · change c • a.2.2.1 = c • a.2.1; rw [j]
    obtain ⟨x,y,z⟩ := p f
    simp only [Pi.smul_apply,sm,x,y,e,mul_smul,← smul_sub,z]
    exact ⟨trivial,trivial,rfl⟩

theorem lift_prod {G A B : Type} [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    (μ : Weights G) (f : G → A) (g : G → B) :
    lift μ (fun t => (f t,g t)) = (lift μ f,lift μ g) :=
  Prod.ext (lift_map μ (fun t => (f t,g t)) (LinearMap.fst ℂ A B))
    (lift_map μ (fun t => (f t,g t)) (LinearMap.snd ℂ A B))

theorem lift_pi {G ι : Type} [Fintype ι] (μ : Weights G) (f : G → ι → V) :
    lift μ f = (fun i => lift μ (fun g => f g i)) :=
  funext fun i => lift_map μ f (LinearMap.proj i)

omit [FiniteDimensional ℂ V] in
theorem residual_iff (d : Sample r V) (w : Rows V) : w ∈ d.residual ↔
    diff d.σ w.1 (Four.zero r) = level w • d.c (Four.zero r) ∧
    (∀ g, diff d.σ w.2.1 g = level w • diff d.σ d.z g) ∧ w.2.2.1 = w.2.1 ∧
    ∃ u : Flag → V, ∀ e : Side,
      diff d.ρ (u (first e)) (x r e) = level w • d.b (x r e) ∧
      diff d.ρ (u (last e)) (y r e) = level w • d.b (y r e) ∧
      u (first e) - u (last e) = w.2.2.2.1 e := Iff.rfl

omit [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] in
theorem level_mk (v w u : V) (a : Side → V) (t : ℂ) :
    level (V := V) (v,w,u,a,t) = t := rfl

theorem solves_iff (d : Sample r V) (μ : Weights (Ordered r 4)) :
    d.Solves μ ↔ lift μ d.column - rhs V ∈ d.residual := by
  have m : lift μ d.column - rhs V = (lift μ d.c.val,lift μ (diff d.σ d.z),
      lift μ (fun g => diff d.σ d.z (Four.turnPair r g)),
      fun e => lift μ (fun g => d.b (side r e g)) - lift μ (fun g => d.b
        (side r e (Four.turnPair r g))),1) := by
    unfold column rhs
    rw [lift_prod,lift_prod,lift_prod,lift_prod,lift_pi]
    simp only [lift_sub,show (fun _ : Ordered r 4 => (0:ℂ)) = 0 from rfl,map_zero,
      Prod.mk_sub_mk,sub_zero,zero_sub,neg_neg]
    rfl
  rw [m,residual_iff]
  simp only [level_mk,one_smul]
  exact ⟨fun h => ⟨h.start,congrFun h.norm.solve,h.norm.agree,h.corners⟩,
    fun ⟨a,b,c,e⟩ => ⟨a,⟨funext b,c⟩,e⟩⟩


/-- A test inside a finite-dimensional vector space. -/
def InSpan (d : Sample r V) : Prop :=
  rhs V ∈ Submodule.span ℂ (Set.range d.column) ⊔ d.residual

theorem inSpan_iff (d : Sample r V) : d.InSpan ↔ ∃ a, d.Solves (weight a) := by
  constructor
  · intro t
    obtain ⟨p,hp,q,hq,e⟩ := Submodule.mem_sup.mp t
    obtain ⟨a,ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hp
    have eq : lift (weight a) d.column = p := (weighted_sum a d.column).trans ha
    refine ⟨a,(d.solves_iff _).mpr ?_⟩
    rw [eq,← e,sub_add_cancel_left]
    exact d.residual.neg_mem hq
  rintro ⟨a,h⟩
  exact Submodule.mem_sup.mpr ⟨_,lift_mem_span (weight a) d.column,_,
    d.residual.neg_mem ((d.solves_iff _).mp h),by abel⟩

theorem inSpan_of_solves (d : Sample r V) {μ : Weights (Ordered r 4)}
    (h : d.Solves μ) : d.InSpan := by
  obtain ⟨a,e⟩ := finite_weights μ d.column
  exact d.inSpan_iff.mpr ⟨a,(d.solves_iff _).mpr (e.symm ▸ (d.solves_iff μ).mp h)⟩

theorem shared
    (fin : ∀ s : Finset (Sample r V), ∃ μ, ∀ d ∈ s, d.Solves μ) :
    ∃ μ : Weights (Ordered r 4), ∀ d : Sample r V, d.Solves μ := by
  simp only [solves_iff] at fin ⊢
  exact simultaneous_mod column (fun _ => rhs V) residual fin

end Sample

end CatLib.Frobenius.Hodge.Weighted

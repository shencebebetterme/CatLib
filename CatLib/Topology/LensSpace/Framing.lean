/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 07:27:56 +08:00
-/
module

public import CatLib.Topology.LensSpace.Cover
public import Mathlib.Topology.Homotopy.Lifting

/-! # Recovering the lens parameter from the topology -/

@[expose] public section
noncomputable section
namespace CatLib.LensSpace.Geometry
open Metric Set Topology
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000


/-- The projection of the solid torus contracts along the boundary section
`t ↦ (t,t)`, whose entire image is identified at parameter one. -/
def sweep (s : unitInterval) (q : Solid) : Solid :=
  (⟨s.val • q.1.val + (1-s.val) • (q.2 : ℂ),
    convex_closedBall (0:ℂ) 1 q.1.property (rim q.2).property s.property.1
      (sub_nonneg.mpr s.property.2) (add_sub_cancel ..)⟩, q.2)

theorem continuous_sweep : Continuous (fun p : unitInterval × Solid => sweep p.1 p.2) := by
  unfold sweep
  fun_prop

theorem sweep_zero (q : Solid) :
    project 1 (sweep 0 q) = project 1 (rim 1,1) := by
  have e : sweep 0 q = (rim q.2,q.2) := by
    refine Prod.ext ?_ rfl
    apply Subtype.ext
    simp [sweep,rim]
  rw [e,rim_eq]
  simp

theorem sweep_one (q : Solid) : sweep 1 q = q := by
  refine Prod.ext ?_ rfl
  apply Subtype.ext
  simp [sweep]

variable {E Y : Type*} [TopologicalSpace E] [TopologicalSpace Y] {p : E → Y}

/-- Any lift on the solid torus descends, since each collapsed circle is connected. -/
theorem lift_descends (hp : IsCoveringMap p) (g : Solid → E) (cg : Continuous g)
    (f : Space 1 → Y) (hg : ∀ q, p (g q) = f (project 1 q))
    (x y : Solid) (h : project 1 x = project 1 y) : g x = g y := by
  rcases x with ⟨z,t⟩
  rcases y with ⟨w,u⟩
  rcases rim_cases 1 _ _ h with e|⟨a,b,ea,eb,v⟩
  · exact congrArg g e
  change z = rim a at ea
  change w = rim b at eb
  subst z w
  change a^1 / t = b^1 / u at v
  simp only [pow_one] at v
  let j := fun s : Circle => (rim (a/t*s),s)
  have cj : Continuous j := by unfold j rim; fun_prop
  have e := hp.const_of_comp (cg.comp cj) (by
    intro s s'
    simp only [Function.comp_apply,hg]
    apply congrArg f
    unfold j
    rw [rim_eq]
    simp) t u
  simp only [Function.comp_apply,j,div_mul_cancel] at e
  rwa [v,div_mul_cancel] at e

/-- Lifting out of the parameter-one space needs only a point over the basepoint. -/
theorem lift_one (hp : IsCoveringMap p) (f : Space 1 → Y) (cf : Continuous f)
    (e : E) (he : p e = f (project 1 (rim 1,1))) :
    ∃ g : Space 1 → E, Continuous g ∧ p ∘ g = f := by
  let H : C(unitInterval × Solid, Y) :=
    ⟨_,cf.comp ((continuous_project 1).comp continuous_sweep)⟩
  let a := ContinuousMap.const Solid e
  have h : ∀ q, H (0,q) = p (a q) := by
    intro q
    change f (project 1 (sweep 0 q)) = p e
    rw [sweep_zero,he]
  let g := fun q => hp.liftHomotopy H a h (1,q)
  have cg : Continuous g := (hp.liftHomotopy H a h).continuous.comp
    (continuous_const.prodMk continuous_id)
  have hg : ∀ q, p (g q) = f (project 1 q) := by
    intro q
    refine (congrFun (hp.liftHomotopy_lifts H a h) (1,q)).trans ?_
    change f (project 1 (sweep 1 q)) = _
    rw [sweep_one]
  have d := lift_descends hp g cg f hg
  refine ⟨descend 1 g cg d,continuous_descend 1 g cg d,?_⟩
  funext x
  obtain ⟨q,rfl⟩ := (quotient 1).surjective x
  rw [Function.comp_apply,descend_project,hg]

def reindex {n m : ℕ} (h : n = m) : Space n ≃ₜ Space m := h ▸ Homeomorph.refl _

/-- A covering of degree n from the parameter-one space bounds the
degree of every connected finite cover of the same base. -/
theorem cover_bound (n : ℕ) [NeZero n] (e : Space n ≃ₜ Y)
    (hp : IsCoveringMap p) (sp : Function.Surjective p)
    [T2Space E] [ConnectedSpace E] (y : Y) : Nat.card (p ⁻¹' {y}) ≤ n := by
  let i := (reindex (one_mul n)).trans e
  let f := i ∘ powerCover 1 n
  have hf : IsLocalHomeomorph f :=
    i.isLocalHomeomorph.comp (covering 1 n).isLocalHomeomorph
  obtain ⟨b,hb⟩ := sp (f (project 1 (rim 1,1)))
  obtain ⟨g,cg,pg⟩ := lift_one hp f hf.continuous b hb
  have lg : IsLocalHomeomorph g :=
    IsLocalHomeomorph.of_comp (pg.symm ▸ hf : IsLocalHomeomorph (p ∘ g))
      hp.isLocalHomeomorph cg
  have sg : Function.Surjective g :=
    Set.range_eq_univ.mp (IsClopen.eq_univ
      ⟨(isCompact_range cg).isClosed,lg.isOpenMap.isOpen_range⟩ (Set.range_nonempty _))
  have eq (x : Space 1) : p (g x) = y ↔ powerCover 1 n x = i.symm y := by
    rw [← Function.comp_apply (f := p) (g := g),pg]
    exact i.toEquiv.eq_symm_apply.symm
  let G : (powerCover 1 n ⁻¹' {i.symm y}) → (p ⁻¹' {y}) :=
    fun x => ⟨g x.val,(eq _).mpr x.property⟩
  have sG : Function.Surjective G := by
    rintro ⟨z,hz⟩
    obtain ⟨x,rfl⟩ := sg z
    exact ⟨⟨x,(eq x).mp hz⟩,rfl⟩
  have card := cover_card 1 n (i.symm y)
  let : Finite (powerCover 1 n ⁻¹' {i.symm y}) :=
    Nat.finite_of_card_ne_zero (card.trans_ne (NeZero.ne n))
  exact (Nat.card_le_card_of_surjective G sG).trans_eq card

/-- Degrees at a point of connected Hausdorff covers with small total space. -/
def degrees (y : Y) : Set ℕ := {k | ∃ (T : Type) (_ : TopologicalSpace T)
    (_ : T2Space T) (_ : ConnectedSpace T) (q : T → Y), IsCoveringMap q ∧
    Function.Surjective q ∧ Nat.card (q ⁻¹' {y}) = k}

theorem degree_mem (d k : ℕ) [NeZero k] (i : Space (d*k) ≃ₜ Y) (y : Y) :
    k ∈ degrees y := by
  refine ⟨Space d,inferInstance,inferInstance,inferInstance,i ∘ powerCover d k,
    (covering d k).homeomorph_comp i,i.surjective.comp (cover_surjective d k),?_⟩
  have e : i ⁻¹' {y} = {i.symm y} := Set.ext fun _ => i.toEquiv.eq_symm_apply.symm
  rw [Set.preimage_comp,e]
  exact cover_card d k _

theorem max_degree (n : ℕ) [NeZero n] (e : Space n ≃ₜ Y) (y : Y) :
    IsGreatest (degrees y) n := by
  refine ⟨degree_mem 1 n ((reindex (one_mul n)).trans e) y,?_⟩
  rintro _ ⟨T,τ,ht,hc,q,hq,sq,rfl⟩
  exact cover_bound n e hq sq y

theorem unbounded_degree (e : Space 0 ≃ₜ Y) (y : Y) : ¬ BddAbove (degrees y) := by
  rintro ⟨m,hm⟩
  exact Nat.not_succ_le_self m (hm
    (degree_mem 0 (m+1) ((reindex (zero_mul _)).trans e) y))

/-- The framing is the supremum of connected covering degrees, with
the natural-number supremum of an unbounded set equal to zero. -/
theorem framing_eq (n : ℕ) (e : Space n ≃ₜ Y) (y : Y) : sSup (degrees y) = n := by
  cases n with
  | zero => exact Nat.sSup_of_not_bddAbove (unbounded_degree e y)
  | succ n => exact (max_degree _ e y).csSup_eq

theorem parameter_eq {m n : ℕ} (e : Space m ≃ₜ Space n) : m = n := by
  let y := e (project m (rim 1,1))
  exact (framing_eq m e y).symm.trans (framing_eq n (Homeomorph.refl _) y)

end CatLib.LensSpace.Geometry

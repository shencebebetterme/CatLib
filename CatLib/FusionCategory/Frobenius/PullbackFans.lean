/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 00:32:36 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.RigidBoundary
public import CatLib.FusionCategory.Frobenius.UniformOrdered

/-! # Frobenius pullback preserves the kernel of the fan test -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion External.Companion.Weights Module Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


namespace Association

open Sphere Hodge Hodge.Weighted groupCohomology
variable {n r ℓ p k : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
    {V : Type} [AddCommGroup V] [Module ℂ V] {U : End ℂ V} {f : FreePair}
    {D : Pencil.Chart first (GroupOf r n)} {σ : GroupOf r n →ₜ* GroupOf r n}
    {ρ : Representation ℂ (GroupOf r n) V} {τ : Representation ℂ (Ordered r n) V}

open External Boundary Constituent

variable {B : cocycles₁ (Rep.of ρ)}

theorem pull_primitive {G : Type} [Group G] {π : Representation ℂ G V}
    (b : cocycles₁ (Rep.of π)) {g x y : G} {v : V}
    (e : g*x = y*g) (h : π y v - v = b y) :
    let w := π g⁻¹ (v + b g)
    π x w - w = b x := by
  intro w
  have d (a c : G) : b (a*c) = π a (b c) + b a := (mem_cocycles₁_iff _).mp b.property a c
  have q := (d g x).symm.trans ((congrArg b.val e).trans (d y g))
  have j : π g w = v + b g := by
    change π g (π g⁻¹ _) = _
    rw [← End.mul_apply,← map_mul,mul_inv_cancel,map_one,End.one_apply]
  have k : π g (π x w - w) = π g (b x) := by
    rw [map_sub,← End.mul_apply,← map_mul,e,map_mul,End.mul_apply,j,map_add]
    rw [← h] at q
    exact add_right_cancel (b := b g) (by rw [q]; abel)
  exact ((End.isUnit_iff _).mp ((Group.isUnit g).map π)).1 k

theorem profinite_primitive (c : PlaceContinuous κ.toRingHom ρ)
    (l : PlaceContinuous κ.toRingHom (fun x => (B x : V)))
    {x y : Ordered r n} {v : V} {q : Ordered r 4 →* Ordered r n}
    (a : q (Four.zero r) = x) (d : q (Four.one r) = y)
    (u : ρ (External.Companion.incl _ x) v - v = B (External.Companion.incl _ x)) (w : ρ (External.Companion.incl _ y) v - v = B (External.Companion.incl _ y)) :
    ∀ z : FreePair, let g := evaluate (External.Companion.incl _ x) (External.Companion.incl _ y) z
    ρ g v - v = B g := by
  let m := (External.Companion.incl (Ordered r n)).comp q
  have h := ((c.map (LinearMap.applyₗ v)).sub (.const v))
  let j := evaluate (External.Companion.incl _ x) (External.Companion.incl _ y)
  refine (h.comp j.continuous).dense_ext (l.comp j.continuous) (incl_dense _) ?_
  intro z
  have a' : m (Four.zero r) = External.Companion.incl _ x := congrArg (External.Companion.incl _) a
  have d' : m (Four.one r) = External.Companion.incl _ y := congrArg (External.Companion.incl _) d
  change ρ (evaluate (External.Companion.incl _ x) (External.Companion.incl _ y) (External.Companion.incl _ z)) v - v =
    B (evaluate (External.Companion.incl _ x) (External.Companion.incl _ y) (External.Companion.incl _ z))
  rw [Primitive.from_loops a' d']
  apply Eq.symm
  apply Sends.all (σ := ρ.comp m) (b := restrict B m) (L := LinearMap.id) (z := v)
    _ ⟨fun _ => rfl,fun _ => rfl⟩
  constructor
  · change B (m (Four.zero r)) = ρ (m (Four.zero r)) v - v
    rw [a',u]
  change B (m (Four.one r)) = ρ (m (Four.one r)) v - v
  rw [d',w]

theorem Testing.pull_fan (t : Testing κ p r n D f σ) (c : PlaceContinuous κ.toRingHom ρ)
    (l : PlaceContinuous κ.toRingHom (fun x => (B x : V)))
    (z : FanExact (restrict B (External.Companion.incl _))) :
    FanExact (restrict B (σ.toMonoidHom.comp (External.Companion.incl _))) := by
  intro i j hi ij jn
  obtain ⟨v,u,w⟩ := z i j hi ij jn
  obtain ⟨q,a,d⟩ := discrete_pair r hi ij (by omega : j < j+1) jn.le
  have m := profinite_primitive c l a d (v := v) u w
  obtain ⟨g,k,_,step⟩ := t.coherent.reaches hi ij (by omega : j < j+1) jn.le
  have e := (step.turn t).action σ.continuous
  have b (x : FreePair) := pull_primitive B (e x) (m (Primitive.forward f x))
  have h := b Growth.first
  have h' := b Growth.second
  simp only [evaluate_first,evaluate_second] at h h'
  exact ⟨ρ g⁻¹ (v + B g),h,h'⟩

/-- Surjectivity on the completed group reflects the vanishing of
a discrete class. No injectivity assumption is needed. -/
theorem Testing.reflects_fan [FiniteDimensional ℂ V] (t : Testing κ p r n D f σ)
    (c : PlaceContinuous κ.toRingHom ρ)
    (h : FanDetection (discrete (ρ.comp σ.toMonoidHom))) :
    FanDetection (discrete ρ) := by
  have := ordered_fg r n
  intro b z
  obtain ⟨w,l,e⟩ := extend_cocycle c b
  have i : restrict w (External.Companion.incl _) = b := Subtype.ext (funext e)
  have y := t.pull_fan c l (B := w) (i.symm ▸ z)
  obtain ⟨v,m⟩ := (H1π_eq_zero_iff _).mp (h _ y)
  have k : ∀ x, ρ (σ x) v - v = w (σ x) :=
    (((c.map (LinearMap.applyₗ v)).sub (.const v)).comp σ.continuous).dense_ext
      (l.comp σ.continuous) (incl_dense _) (fun g => congrFun m g)
  refine (H1π_eq_zero_iff _).mpr ⟨v,funext fun g => ?_⟩
  change ρ (External.Companion.incl _ g) v - v = b g
  rw [← e]
  obtain ⟨x,j⟩ := t.onto (External.Companion.incl _ g)
  rw [← j,k]

/-- All iterates of a failed fan test fail with the very same arithmetic
operator acting on the same profinite group. -/
theorem Testing.fan_iterate [FiniteDimensional ℂ V] (t : Testing κ p r n D f σ)
    (c : PlaceContinuous κ.toRingHom ρ) (u : ¬ FanDetection (discrete ρ)) (i : ℕ) :
    ¬ FanDetection (discrete (ρ.comp (Pencil.power σ.toMonoidHom i))) := by
  induction i with
  | zero => exact u
  | succ i ih =>
    have a : Continuous (Pencil.power σ.toMonoidHom i) := by
      rw [show (Pencil.power σ.toMonoidHom i : GroupOf r n → GroupOf r n) = σ^[i]
        from funext (Pencil.power_iterate _ _)]
      exact σ.continuous.iterate _
    have e : Pencil.power σ.toMonoidHom (i+1) =
        (Pencil.power σ.toMonoidHom i).comp σ.toMonoidHom := by
      apply MonoidHom.ext
      intro x
      rw [Pencil.power_iterate,MonoidHom.comp_apply,Pencil.power_iterate,iterate_succ_apply]
    rw [e]
    exact fun b => ih (t.reflects_fan (c.comp a) b)

end Association

end CatLib.Frobenius.Growth

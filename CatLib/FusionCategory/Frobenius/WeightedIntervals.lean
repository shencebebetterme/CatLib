/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 17:50:41 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SimultaneousWeights

/-! # Natural four-point representatives from common scalar weights -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Hodge.Weighted
open groupCohomology Boundary Sphere Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {r : ℕ} {V W : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

variable {μ : Weights (Ordered r 4)} {σ τ : Representation ℂ (Ordered r 4) V}

def diff {G : Type} [Group G] (σ : Representation ℂ G V) (z : V) (g : G) : V :=
  σ g z - z

def orient (r : ℕ) : Bool → Ordered r 4 →* Ordered r 4
  | false => MonoidHom.id _
  | true => Four.turnPair r

def localValue (μ : Weights (Ordered r 4)) (b : Ordered r 4 → V) (i : Bool) :=
  lift μ (fun g => b (orient r i g))

structure Normalized (μ : Weights (Ordered r 4))
    (σ : Representation ℂ (Ordered r 4) V) (z : V) : Prop where
  solve : diff σ (lift μ (diff σ z)) = diff σ z
  agree : lift μ (fun g => diff σ z (Four.turnPair r g)) = lift μ (diff σ z)

theorem Normalized.oriented {z : V} (h : Normalized μ σ z) (i : Bool) :
    localValue μ (diff σ z) i = lift μ (diff σ z) := by
  cases i
  · rfl
  · exact h.agree

structure System (μ : Weights (Ordered r 4)) (V : Type) [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] : Prop where
  start : ∀ σ : Representation ℂ (Ordered r 4) V, σ.IsSemisimpleRepresentation →
    ∀ b : cocycles₁ (Rep.of σ), diff σ (lift μ b.val) (Four.zero r) = b (Four.zero r)
  norm : ∀ σ : Representation ℂ (Ordered r 4) V, σ.IsSemisimpleRepresentation →
    ∀ z, Normalized μ σ z

def path (μ : Weights (Ordered r 4)) (σ : Representation ℂ (Ordered r 4) V)
    (i j : Bool) (g : Ordered r 4) : cocycles₁ (Rep.of σ) →ₗ[ℂ] V where
  toFun b := b g - σ g (localValue μ b.val j) + localValue μ b.val i
  map_add' b c := by
    have e (i : Bool) : localValue μ (b+c).val i =
        localValue μ b.val i + localValue μ c.val i :=
      map_add (lift μ) (fun g => b (orient r i g)) (fun g => c (orient r i g))
    rw [e,e,map_add]
    change b g + c g - _ + _ = _
    abel
  map_smul' a b := by
    have e (i : Bool) : localValue μ (a • b).val i = a • localValue μ b.val i :=
      map_smul (lift μ) a (fun g => b (orient r i g))
    rw [e,e,map_smul,RingHom.id_apply,smul_add,smul_sub]; rfl

variable (h : System μ V)

def interval (s : σ.IsSemisimpleRepresentation) (h : System μ V) : Interval (Rep.of σ) where
  path := path μ σ
  compose i j k g f b := by
    simp only [path,LinearMap.coe_mk,AddHom.coe_mk,(mem_cocycles₁_iff b).mp b.2,
      map_mul,Module.End.mul_apply,map_add,map_sub]
    abel
  represents i b := ⟨localValue μ b.val i,fun g => by
    change b g - σ g _ + _ = b g - (σ g _ - _)
    abel⟩
  exact_zero b zero i j g := by
    obtain ⟨z,hz⟩ := (H1π_eq_zero_iff b).mp zero
    have e : b.val = diff σ z := hz.symm
    change b.val g - σ g (localValue μ b.val j) + localValue μ b.val i = 0
    rw [e,(h.norm σ s z).oriented,(h.norm σ s z).oriented]
    have q := congrFun (h.norm σ s z).solve g
    rw [← q]
    unfold diff
    abel
  start b := by
    change b _ - σ _ (lift μ b.val) + lift μ b.val = 0
    rw [← h.start σ s b]
    unfold diff
    abel
  finish b := by
    have rev := Four.ss_reverse (fun _ : Unit => σ) () s
    have e := h.start _ rev (restrict b (Four.turnPair r))
    change σ (Four.turnPair r (Four.zero r)) (localValue μ b.val true) -
      localValue μ b.val true = b (Four.turnPair r (Four.zero r)) at e
    rw [(Four.turnPair_endpoints r).1] at e
    change b _ - σ _ (localValue μ b.val true) + localValue μ b.val true = 0
    rw [← e]; abel

theorem preserves (h : System μ V) (s : σ.IsSemisimpleRepresentation)
    (t : τ.IsSemisimpleRepresentation)
    (e : Bool → Bool) (f : Ordered r 4 →* Ordered r 4)
    (ends : ∀ i g, orient r (e i) g = f (orient r i g))
    (L : Module.End ℂ V) (he : ∀ g x, L (σ (f g) x) = τ g (L x)) :
    Preserves (interval s h).toIntegral (interval t h).toIntegral e f L := by
  rintro b c ⟨z,hz⟩ i j g
  have d := h.norm τ t z
  have v (k) : L (localValue μ b.val (e k)) = localValue μ c.val k + lift μ (diff τ z) := by
    rw [← d.oriented k]
    unfold localValue
    rw [lift_map,← map_add]
    refine congrArg (lift μ) (funext fun x => ?_)
    rw [ends]
    exact (sub_eq_iff_eq_add'.mp (hz _))
  change L (b (f g) - σ (f g) (localValue μ b.val (e j)) + localValue μ b.val (e i)) =
    c g - τ g (localValue μ c.val j) + localValue μ c.val i
  have a : L (b (f g)) - c g = diff τ (lift μ (diff τ z)) g := by
    rw [d.solve]; exact hz _
  rw [map_add,map_sub,he,v,v,map_add,eq_add_of_sub_eq a]
  unfold diff
  abel

def System.forms (h : System μ V) : FourForms V r where
  form _ s := interval s h
  flat _ _ s t := preserves h s t id (MonoidHom.id _) (fun _ _ => rfl)
  swap _ _ s t := preserves h s t Bool.not (Four.turnPair r) (by
    rintro (_|_) g
    · rfl
    exact (Four.turnPair_involutive r g).symm)

theorem period (h : System μ V) (s : σ.IsSemisimpleRepresentation)
    (b : cocycles₁ (Rep.of σ)) :
    (h.forms.form σ s).value b = lift μ b.val - lift μ (fun g => b (Four.turnPair r g)) := by
  change b 1 - σ 1 (lift μ (fun g => b (Four.turnPair r g))) + lift μ b.val = _
  rw [cocycles₁_map_one,map_one σ,Module.End.one_apply]
  abel

end CatLib.Frobenius.Hodge.Weighted
